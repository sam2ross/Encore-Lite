// Whether an installed app still waits for encore-patch. Shared by EncoreLaunch and its test on the Mac.
#import <Foundation/Foundation.h>
#import "../AppleApps.h"
#import "../../shims/common/SystemVersion.h"
#include <arpa/inet.h>
#include <fcntl.h>
#include <string.h>
#include <unistd.h>

// Written by encore-patch (publish in patcher/main.mm): the paths of the apps it will not adapt now, because the user restored them
// or adapting them failed ("left"), and why it failed ("failed"). Without the file nothing is held back.
#define ENCORE_LAUNCH_STATE @"/private/var/tmp/encore-launch.plist"
#define ENCORE_LAUNCH_MARKS @"/private/var/tmp/encore-decrypted"

// Is the program as the App Store delivered it? encore-patch replaces it last, so this also tells when it has finished.
// `built`: the iOS it was built for, as 0x00MMmmpp, or 0.
static BOOL encoreProgram(NSString *program, uint32_t *built) {
    *built = 0;
    int fd = open(program.fileSystemRepresentation, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0) return NO;
    uint32_t header[8] = {0}; NSMutableData *commands = nil;
    if (pread(fd, header, 32, 0) == 32 && header[0] == 0xFEEDFACF && header[5] < (16 << 20)) {
        commands = [NSMutableData dataWithLength:header[5]];
        if (pread(fd, commands.mutableBytes, header[5], 32) != (ssize_t)header[5]) commands = nil;
    }
    close(fd);
    const uint8_t *bytes = commands.bytes; size_t size = commands.length; BOOL encrypted = NO;
    for (size_t at = 0, i = 0; i < header[4] && at + 8 <= size; i++) {
        uint32_t cmd = 0, cmdsize = 0;
        memcpy(&cmd, bytes + at, 4); memcpy(&cmdsize, bytes + at + 4, 4);
        if (cmdsize < 8 || cmdsize > size - at) return NO;
        if (cmd == 0x2c && cmdsize >= 24) { uint32_t cryptid = 0; memcpy(&cryptid, bytes + at + 16, 4); encrypted = cryptid != 0; }    // LC_ENCRYPTION_INFO_64
        if (cmd == 0x32 && cmdsize >= 24) memcpy(built, bytes + at + 12, 4);        // LC_BUILD_VERSION
        if (cmd == 0x25 && cmdsize >= 16) memcpy(built, bytes + at + 8, 4);         // LC_VERSION_MIN_IPHONEOS
        at += cmdsize;
    }
    return encrypted;
}
static BOOL encoreEncrypted(NSString *program) { uint32_t built; return encoreProgram(program, &built); }

// The iOS a Mach-O (thin arm64 or universal arm64 slice) was built for, as 0x00MMmmpp, or 0.
static uint32_t encoreBinaryBuilt(NSString *path) {
    int fd = open(path.fileSystemRepresentation, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0) return 0;
    uint32_t header[8] = {0}; off_t base = 0;
    BOOL ok = pread(fd, header, 32, 0) == 32;
    if (ok && ntohl(header[0]) == 0xCAFEBABE) {
        uint32_t n = ntohl(header[1]); if (n > 16) n = 16;
        uint32_t arch[16 * 5];
        ok = n && pread(fd, arch, n * 20, 8) == (ssize_t)(n * 20);
        if (ok) {
            for (uint32_t i = 0; i < n; i++) {
                if (ntohl(arch[i * 5]) == 0x0100000c && (ntohl(arch[i * 5 + 1]) & 0xffffff) != 2 /* arm64e */) {
                    base = ntohl(arch[i * 5 + 2]);
                    break;
                }
            }
            ok = base && pread(fd, header, 32, base) == 32;
        }
    }
    NSMutableData *commands = nil;
    if (ok && header[0] == 0xFEEDFACF && header[5] < (16 << 20)) {
        commands = [NSMutableData dataWithLength:header[5]];
        if (pread(fd, commands.mutableBytes, header[5], base + 32) != (ssize_t)header[5]) commands = nil;
    }
    close(fd);
    const uint8_t *bytes = commands.bytes; size_t size = commands.length; uint32_t built = 0;
    for (size_t at = 0, i = 0; i < header[4] && at + 8 <= size; i++) {
        uint32_t cmd = 0, cmdsize = 0;
        memcpy(&cmd, bytes + at, 4); memcpy(&cmdsize, bytes + at + 4, 4);
        if (cmdsize < 8 || cmdsize > size - at) return 0;
        if (cmd == 0x32 && cmdsize >= 24) memcpy(&built, bytes + at + 12, 4);       // LC_BUILD_VERSION
        if (cmd == 0x25 && cmdsize >= 16) memcpy(&built, bytes + at + 8, 4);        // LC_VERSION_MIN_IPHONEOS
        at += cmdsize;
    }
    return built;
}

// Highest iOS version any embedded framework or dylib in Frameworks/ was built for, or 0.
static uint32_t encoreFrameworksBuilt(NSString *app) {
    NSString *dir = [app stringByAppendingPathComponent:@"Frameworks"];
    uint32_t highest = 0;
    for (NSString *name in [NSFileManager.defaultManager contentsOfDirectoryAtPath:dir error:nil]) {
        if ([name isEqual:@"encore-lite"] || [name isEqual:@"e"]) continue;
        NSString *path = [dir stringByAppendingPathComponent:name];
        if ([name.pathExtension isEqual:@"framework"]) {
            NSDictionary *info = [NSDictionary dictionaryWithContentsOfFile:[path stringByAppendingPathComponent:@"Info.plist"]];
            id raw = info[@"CFBundleExecutable"];
            NSString *exec = [raw isKindOfClass:NSString.class] && [(NSString *)raw length] ? raw : name.stringByDeletingPathExtension;
            path = [path stringByAppendingPathComponent:exec];
        } else if (![name.pathExtension isEqual:@"dylib"]) continue;
        const uint32_t b = encoreBinaryBuilt(path);
        if (b > highest) highest = b;
    }
    return highest;
}

// Why encore-patch could not adapt the app, if it is still as the App Store delivered it.
static NSString *encoreFailure(NSString *app, NSString *state) {
    NSDictionary *failed = [NSDictionary dictionaryWithContentsOfFile:state][@"failed"];
    if (![failed isKindOfClass:NSDictionary.class]) return nil;
    NSString *(^plain)(NSString *) = ^(NSString *path) { return [path hasPrefix:@"/private/"] ? [path substringFromIndex:8] : path; };
    for (NSString *path in failed) {
        if (![plain(path) isEqual:plain(app)] || ![failed[path] isKindOfClass:NSString.class]) continue;
        NSString *program = [NSDictionary dictionaryWithContentsOfFile:[app stringByAppendingPathComponent:@"Info.plist"]][@"CFBundleExecutable"];
        return [program isKindOfClass:NSString.class] && encoreEncrypted([app stringByAppendingPathComponent:program]) ? failed[path] : nil;
    }
    return nil;
}

static BOOL encoreWaitsOn(NSString *app, NSString *state, NSString *marks, uint32_t host) {
    if (![app containsString:@"/containers/Bundle/Application/"]) return NO;
    NSArray *left = [NSDictionary dictionaryWithContentsOfFile:state][@"left"];
    if (![left isKindOfClass:NSArray.class]) return NO;
    NSString *(^plain)(NSString *) = ^(NSString *path) { return [path hasPrefix:@"/private/"] ? [path substringFromIndex:8] : path; };
    for (NSString *path in left) if ([path isKindOfClass:NSString.class] && [plain(path) isEqual:plain(app)]) return NO;
    NSDictionary *info = [NSDictionary dictionaryWithContentsOfFile:[app stringByAppendingPathComponent:@"Info.plist"]];
    NSString *minimum = info[@"MinimumOSVersion"], *program = info[@"CFBundleExecutable"], *identifier = info[@"CFBundleIdentifier"];
    for (id value in @[minimum ?: @0, program ?: @0, identifier ?: @0]) if (![value isKindOfClass:NSString.class]) return NO;
    const uint32_t required = ELVersionNumber(minimum);
    if (ELAppleIdentifier(identifier)) return NO;       // as in automaticPass
    uint32_t built; BOOL encrypted = encoreProgram([app stringByAppendingPathComponent:program], &built);
    // Installed from decrypt.day: not encrypted, but marked until it is signed again (waitingMark in patcher/main.mm).
    // The mark names the copy that is being replaced, if there is one.
    NSString *replaced = [NSString stringWithContentsOfFile:[marks stringByAppendingPathComponent:identifier] encoding:NSUTF8StringEncoding error:nil];
    if (!encrypted && replaced && ![plain(replaced) isEqual:plain(app)]) return YES;
    if (required >= (26u << 16)) return NO;             // encrypted in a way iOS 16 cannot open: nobody will patch it
    // Keep this in sync with installedApps in patcher/main.mm.
    if (built && built <= host) {
        const uint32_t fw = encoreFrameworksBuilt(app);
        if (fw > built) built = fw;
        if (built <= host) return NO;
    }
    return encrypted && required > host;
}

static inline BOOL encoreWaits(NSString *app, NSString *state, NSString *marks) {
    return encoreWaitsOn(app, state, marks, ELHostVersion());
}
