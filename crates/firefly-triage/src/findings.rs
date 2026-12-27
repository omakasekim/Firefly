//! What is worth a look, from everything the other parts found.

use std::collections::{BTreeMap, BTreeSet};

use firefly_lift::{Format, Image};

use crate::code::{Code, Odd};
use crate::signature::Signature;
use crate::{Encoding, Finding, IocKind, Triage};

/// Functions of the system that belong together. One of them is ordinary; `need` of them are a sign.
struct Ability {
    title: &'static str,
    technique: &'static str,
    weight: u8,
    need: usize,
    names: &'static [&'static str],
}

const fn ability(
    title: &'static str,
    technique: &'static str,
    weight: u8,
    need: usize,
    names: &'static [&'static str],
) -> Ability {
    Ability { title, technique, weight, need, names }
}

/// Names without the `A`, `W` or `Ex` at the end; an entry with a slash wants one of its names.
const ABILITIES: [Ability; 16] = [
    ability(
        "Can write into other programs",
        "T1055 Process Injection",
        75,
        3,
        &[
            "OpenProcess/CreateProcess/NtOpenProcess",
            "VirtualAllocEx/NtAllocateVirtualMemory/NtMapViewOfSection",
            "WriteProcessMemory/NtWriteVirtualMemory/NtMapViewOfSection",
            "CreateRemoteThread/NtCreateThreadEx/RtlCreateUserThread/QueueUserAPC/NtQueueApcThread/SetThreadContext",
        ],
    ),
    ability(
        "Can replace the code of a program it starts",
        "T1055.012 Process Hollowing",
        80,
        3,
        &[
            "CreateProcess/CreateProcessInternal",
            "NtUnmapViewOfSection/ZwUnmapViewOfSection",
            "WriteProcessMemory/NtWriteVirtualMemory",
            "SetThreadContext/Wow64SetThreadContext/NtSetContextThread",
        ],
    ),
    ability(
        "Can log keys",
        "T1056.001 Keylogging",
        55,
        1,
        &["SetWindowsHook", "GetAsyncKeyState", "RegisterRawInputDevices"],
    ),
    ability(
        "Can take pictures of the screen",
        "T1113 Screen Capture",
        40,
        3,
        &["GetDC/GetWindowDC/CreateDCA/CreateDCW", "CreateCompatibleBitmap", "BitBlt/StretchBlt"],
    ),
    ability("Reads the clipboard", "T1115 Clipboard Data", 30, 2, &["OpenClipboard", "GetClipboardData"]),
    ability(
        "Looks for debuggers",
        "T1622 Debugger Evasion",
        35,
        1,
        &["IsDebuggerPresent/CheckRemoteDebuggerPresent", "NtSetInformationThread", "ptrace"],
    ),
    ability(
        "Lists running programs",
        "T1057 Process Discovery",
        25,
        2,
        &["CreateToolhelp32Snapshot", "Process32First", "Process32Next", "EnumProcesses/K32EnumProcesses"],
    ),
    ability(
        "Loads files from the net",
        "T1105 Ingress Tool Transfer",
        50,
        1,
        &["URLDownloadToFile", "URLDownloadToCacheFile"],
    ),
    ability(
        "Speaks HTTP",
        "T1071.001 Web Protocols",
        25,
        2,
        &[
            "InternetOpen/WinHttpOpen",
            "InternetConnect/WinHttpConnect",
            "HttpSendRequest/WinHttpSendRequest",
            "InternetReadFile/WinHttpReadData",
            "InternetOpenUrl",
        ],
    ),
    ability(
        "Installs or changes services",
        "T1543.003 Windows Service",
        45,
        1,
        &["CreateService", "ChangeServiceConfig"],
    ),
    ability(
        "Changes its rights",
        "T1134 Access Token Manipulation",
        35,
        2,
        &[
            "OpenProcessToken/NtOpenProcessToken",
            "AdjustTokenPrivileges",
            "LookupPrivilegeValue",
            "DuplicateToken",
            "ImpersonateLoggedOnUser",
            "CreateProcessWithToken/CreateProcessAsUser",
        ],
    ),
    ability(
        "Encrypts with the functions of Windows",
        "T1486 Data Encrypted for Impact",
        30,
        2,
        &[
            "CryptEncrypt/BCryptEncrypt",
            "CryptGenKey/CryptImportKey/CryptDeriveKey/BCryptGenerateSymmetricKey",
            "CryptAcquireContext/BCryptOpenAlgorithmProvider",
        ],
    ),
    ability(
        "Decrypts what Windows keeps for the user",
        "T1555 Credentials from Password Stores",
        45,
        1,
        &["CryptUnprotectData"],
    ),
    ability(
        "Ends programs that hold files open",
        "T1489 Service Stop",
        50,
        2,
        &["RmStartSession", "RmGetList", "RmRegisterResources"],
    ),
    ability(
        "Makes memory executable",
        "T1620 Reflective Code Loading",
        25,
        1,
        &["VirtualProtect", "NtProtectVirtualMemory", "mprotect", "memfd_create"],
    ),
    ability(
        "Touches the scanner for scripts",
        "T1562.001 Disable or Modify Tools",
        60,
        1,
        &["AmsiScanBuffer", "AmsiInitialize"],
    ),
];

fn stem(name: &str) -> &str {
    // `LoadLibraryExW` is `LoadLibrary`; but `VirtualAllocEx` is a function of its own.
    let short = name.strip_suffix(['A', 'W']).filter(|s| s.ends_with(|c: char| c.is_ascii_lowercase())).unwrap_or(name);
    if matches!(short, "SetWindowsHookEx" | "DuplicateTokenEx" | "Process32FirstW" | "Process32NextW") {
        short.trim_end_matches(['W']).trim_end_matches("Ex")
    } else {
        short
    }
}

/// The first six, and how many others there are. What was found in several places is named and counted once.
fn list<T: ToString>(items: impl Iterator<Item = T>) -> String {
    let mut seen = BTreeSet::new();
    let all: Vec<String> = items.map(|i| i.to_string()).filter(|i| seen.insert(i.clone())).collect();
    let more = all.len().saturating_sub(6);
    let text = all[..all.len() - more].join(", ");
    if more == 0 { text } else { format!("{text} and {more} more") }
}

pub(crate) fn collect(image: Option<&Image>, code: &Code, signature: &Signature, t: &mut Triage) {
    let mut out: Vec<Finding> = Vec::new();
    abilities(t, signature, &mut out);
    // What is in the signature is not listed together with the rest, where nobody would see that it is there.
    for signed in [false, true] {
        hidden(t, |offset| signature.has(offset) == signed, &mut out);
    }
    instructions(image, code, &mut out);
    t.findings.append(&mut out);
}

/// Rules that matched. Each can have places in the signature and others.
pub(crate) fn rules(signature: &Signature, t: &mut Triage) {
    for m in t.yara.iter().flat_map(|y| &y.matches) {
        let about = m.meta.iter().find(|m| m.0 == "description").map(|m| format!(": {}", m.1));
        let signed = m.places.iter().filter(|p| signature.has(p.1)).count();
        let signed = if signed == 0 { String::new() } else { format!(", {signed} of them in the code signature") };
        t.findings.push(Finding {
            title: format!("YARA rule {}", m.rule),
            detail: format!("{} places{signed}{}", m.places.len(), about.unwrap_or_default()),
            addr: None,
            offset: m.places.first().map(|p| p.1),
            weight: 80,
            sure: true,
            technique: None,
        });
    }
}

/// Where each function of the system was named, and how.
fn abilities(t: &Triage, signature: &Signature, out: &mut Vec<Finding>) {
    let mut named: BTreeMap<&str, (u8, &'static str, Option<u64>)> = BTreeMap::new();
    let mut add = |name, rank, how, addr| {
        let e = named.entry(name).or_insert((rank, how, addr));
        if rank < e.0 {
            *e = (rank, how, addr);
        }
    };
    for i in &t.imports {
        add(stem(i.name.trim_start_matches('_')), 0, "imported", None);
    }
    for h in t.api_hashes.iter().filter(|h| h.sure) {
        let how = if signature.has(h.offset) { "by hash in the code signature" } else { "by hash" };
        add(stem(h.name.rsplit('!').next().unwrap_or(&h.name)), 1, how, h.addr);
    }
    for s in &t.strings {
        if s.text.len() < 40 && s.text.bytes().all(|b| b.is_ascii_alphanumeric()) {
            let how = if signature.has(s.offset) { "by name in the code signature" } else { "by name" };
            add(stem(&s.text), 2, how, s.addr);
        }
    }
    for a in &ABILITIES {
        let hit = |n: &&str| n.split('/').find_map(|n| named.get_key_value(n));
        let hits: BTreeMap<&str, _> = a.names.iter().filter_map(hit).map(|(k, v)| (*k, *v)).collect();
        if hits.len() < a.need {
            continue;
        }
        // Names that are only strings may be messages; hidden ones count more.
        let least = hits.values().map(|h| h.0).max().unwrap_or(0);
        let weight = if least == 1 { (a.weight + 10).min(100) } else { a.weight };
        out.push(Finding {
            title: a.title.into(),
            detail: list(hits.iter().map(|(n, h)| format!("{n} ({})", h.1))),
            addr: hits.values().find_map(|h| h.2),
            offset: None,
            weight,
            sure: false,
            technique: Some(a.technique.into()),
        });
    }
}

/// What was found in the bytes, of those places that count `here`.
fn hidden(t: &Triage, here: impl Fn(u64) -> bool, out: &mut Vec<Finding>) {
    let mut push = |title: &str, detail, addr, offset, weight, technique: Option<&str>| {
        let (title, technique) = (title.to_string(), technique.map(Into::into));
        out.push(Finding { title, detail, addr, offset, weight, sure: false, technique });
    };
    let plain = |e: Encoding| matches!(e, Encoding::Ascii | Encoding::Utf8 | Encoding::Utf16);
    let coded: Vec<_> = t.strings.iter().filter(|s| here(s.offset) && !plain(s.encoding)).collect();
    let on_stack = |e: Encoding| matches!(e, Encoding::Stack | Encoding::StackUtf16);
    for (stack, title, weight) in [(false, "Encoded strings", 45), (true, "Strings built on the stack", 35)] {
        let of: Vec<_> = coded.iter().filter(|s| on_stack(s.encoding) == stack).collect();
        if let Some(first) = of.first() {
            let short = |s: &str| s.chars().take(60).collect::<String>();
            let detail = list(of.iter().map(|s| format!("{:?}", short(&s.text))));
            push(title, detail, first.addr, Some(first.offset), weight, Some("T1027 Obfuscated Files or Information"));
        }
    }
    let hashes: Vec<_> = t.api_hashes.iter().filter(|h| here(h.offset) && h.sure).collect();
    if let Some(first) = hashes.first() {
        let detail = list(hashes.iter().map(|h| format!("{} ({}, {:#010x})", h.name, h.algorithm, h.hash)));
        push(
            "Functions looked up by hash",
            detail,
            first.addr,
            Some(first.offset),
            70,
            Some("T1027.007 Dynamic API Resolution"),
        );
    }
    let iocs: Vec<_> = t.iocs.iter().filter(|i| here(i.offset)).collect();
    let net = |i: &&&crate::Ioc| {
        !i.common && matches!(i.kind, IocKind::Url | IocKind::Domain | IocKind::Ipv4 | IocKind::Ipv6)
    };
    if let Some(first) = iocs.iter().find(net) {
        // The first in the list are the hidden ones.
        let weight = if plain(first.encoding) { 40 } else { 65 };
        let detail = list(iocs.iter().filter(net).map(|i| i.defanged.clone()));
        push("Addresses in the net", detail, first.addr, Some(first.offset), weight, None);
    }
    for (kind, title, weight, technique) in [
        (IocKind::Command, "Command lines", 45, Some("T1059 Command and Scripting Interpreter")),
        (IocKind::Wallet, "Addresses of cryptocurrencies", 50, None),
        (IocKind::Pipe, "Named pipes", 20, None),
    ] {
        let of: Vec<_> = iocs.iter().filter(|i| i.kind == kind).collect();
        if let Some(first) = of.first() {
            let detail = list(of.iter().map(|i| i.defanged.clone()));
            push(title, detail, first.addr, Some(first.offset), weight, technique);
        }
    }
    let start = |i: &&&crate::Ioc| {
        let low = i.raw.to_ascii_lowercase();
        i.kind == IocKind::Registry
            && (low.contains("currentversion\\run") || low.contains("\\services\\") || low.contains("winlogon"))
            || i.kind == IocKind::Path
                && (low.contains("/etc/cron")
                    || low.contains("launchagents")
                    || low.contains("launchdaemons")
                    || low.contains("/etc/systemd"))
    };
    if let Some(first) = iocs.iter().find(start) {
        let detail = list(iocs.iter().filter(start).map(|i| i.raw.clone()));
        push(
            "Places that start programs with the system",
            detail,
            first.addr,
            Some(first.offset),
            50,
            Some("T1547 Boot or Logon Autostart Execution"),
        );
    }
    let crypto: Vec<_> = t.crypto.iter().filter(|c| here(c.offset)).collect();
    if let Some(first) = crypto.first() {
        let what: BTreeSet<&str> = crypto.iter().map(|c| c.algorithm.as_str()).collect();
        push("Constants of ciphers and checks", list(what.iter()), first.addr, Some(first.offset), 15, None);
    }
}

fn instructions(image: Option<&Image>, code: &Code, out: &mut Vec<Finding>) {
    let windows = image.is_some_and(|i| i.format == Format::Pe);
    for (what, at) in &code.odd {
        let (title, weight, technique) = match what {
            Odd::Syscall if windows => ("Calls the kernel itself", 65, "T1106 Native API"),
            // On other systems the C library and programs without one do this, too.
            Odd::Syscall => ("Calls the kernel itself", 15, "T1106 Native API"),
            Odd::Peb if windows => ("Reads the process block", 35, "T1027.007 Dynamic API Resolution"),
            Odd::Peb => continue,
            Odd::Timing => ("Reads the time stamp counter", 15, "T1497.003 Time Based Evasion"),
            Odd::Hypervisor => ("Asks which processor it runs on", 10, "T1497.001 System Checks"),
            Odd::DebugTrap => ("Traps for debuggers", 30, "T1622 Debugger Evasion"),
            Odd::XorLoop => ("Loops that xor bytes", 30, "T1140 Deobfuscate/Decode Files or Information"),
        };
        out.push(Finding {
            title: title.into(),
            detail: format!("at {}", list(at.iter().map(|a| format!("{a:#x}")))),
            addr: at.first().copied(),
            offset: at.first().and_then(|a| image.and_then(|i| Some(i.offset_of(*a)? + i.offset))),
            weight,
            sure: false,
            technique: Some(technique.into()),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stems() {
        for (name, want) in [
            ("URLDownloadToFileW", "URLDownloadToFile"),
            ("SetWindowsHookExA", "SetWindowsHook"),
            ("VirtualAllocEx", "VirtualAllocEx"),
            ("CreateDCA", "CreateDCA"),
            ("Process32FirstW", "Process32First"),
        ] {
            assert_eq!(stem(name), want);
        }
    }

    #[test]
    fn each_is_named_once() {
        assert_eq!(list(["b", "a", "b", "a"].iter()), "b, a");
        assert_eq!(list([1, 2, 3, 4, 5, 6, 6, 1].iter()), "1, 2, 3, 4, 5, 6");
        assert_eq!(list([1, 1, 2, 3, 4, 5, 6, 7, 8, 8].iter()), "1, 2, 3, 4, 5, 6 and 2 more");
        assert_eq!(list(std::iter::empty::<u8>()), "");
    }
}
