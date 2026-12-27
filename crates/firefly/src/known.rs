//! What functions of the C library and of Windows take and give back, as far as it helps to read a call of them: a file has
//! only their names. None of this is used by a check.

use std::collections::HashMap;
use std::sync::LazyLock;

use firefly_ir::{Abi, Width};

use crate::shape::{Kind, Shape};

/// In each line the bits of the result, and after the name what the function is given: `s` a text of bytes, `w` one of units
/// of 16 bits, `p` any other address, a number for one of so many bits, and `+` for more, as the function is told.
const KNOWN: &str = "
32 puts s
32 printf s +
32 fprintf p s +
32 dprintf 32 s +
32 sprintf s s +
32 snprintf s 64 s +
32 vprintf s p
32 vfprintf p s p
32 vsprintf s s p
32 vsnprintf s 64 s p
32 __printf_chk 32 s +
32 __fprintf_chk p 32 s +
32 __sprintf_chk s 32 64 s +
32 __snprintf_chk s 64 32 64 s +
32 putchar 32
32 putc 32 p
32 fputc 32 p
32 fputs s p
32 getchar
32 getc p
32 fgetc p
64 fgets s 32 p
64 gets s
32 scanf s +
32 sscanf s s +
32 fscanf p s +
64 fopen s s
64 fopen64 s s
64 fdopen 32 s
64 freopen s s p
32 fclose p
32 fflush p
64 fread p 64 64 p
64 fwrite p 64 64 p
32 fseek p 64 32
64 ftell p
0 rewind p
32 feof p
32 ferror p
32 fileno p
0 perror s
64 popen s s
32 pclose p
32 remove s
32 rename s s
64 tmpfile
64 malloc 64
64 calloc 64 64
64 realloc p 64
0 free p
64 memcpy p p 64
64 memmove p p 64
64 memset p 32 64
32 memcmp p p 64
64 memchr p 32 64
64 memmem p 64 p 64
0 bcopy p p 64
0 bzero p 64
64 __memcpy_chk p p 64 64
64 __memmove_chk p p 64 64
64 __memset_chk p 32 64 64
64 __strcpy_chk s s 64
64 __strcat_chk s s 64
64 strlen s
64 strnlen s 64
64 strcpy s s
64 strncpy s s 64
64 stpcpy s s
64 strcat s s
64 strncat s s 64
32 strcmp s s
32 strncmp s s 64
32 strcasecmp s s
32 strncasecmp s s 64
32 _stricmp s s
32 _strnicmp s s 64
64 strchr s 32
64 strrchr s 32
64 strstr s s
64 strcasestr s s
64 strtok s s
64 strtok_r s s p
64 strpbrk s s
64 strspn s s
64 strcspn s s
64 strdup s
64 strndup s 64
64 strerror 32
64 strtol s p 32
64 strtoul s p 32
64 strtoll s p 32
64 strtoull s p 32
32 atoi s
64 atol s
64 atoll s
64 wcslen p
64 wcscpy p p
64 wcscat p p
32 wcscmp p p
32 _wcsicmp w w
64 wcschr p 32
64 wcsstr p p
64 getenv s
32 setenv s s 32
32 putenv s
32 unsetenv s
32 system s
0 exit 32
0 _exit 32
0 abort
32 atexit p
32 rand
0 srand 32
64 random
0 srandom 32
32 getentropy p 64
64 getrandom p 64 32
0 qsort p 64 64 p
64 bsearch p p 64 64 p
32 toupper 32
32 tolower 32
32 isalpha 32
32 isdigit 32
32 isalnum 32
32 isspace 32
64 time p
64 clock
64 localtime p
64 gmtime p
64 mktime p
64 strftime s 64 s p
32 gettimeofday p p
32 clock_gettime 32 p
32 nanosleep p p
32 sleep 32
32 usleep 32
32 open s 32 +
32 open64 s 32 +
32 openat 32 s 32 +
32 creat s 32
32 close 32
64 read 32 p 64
64 write 32 p 64
64 pread 32 p 64 64
64 pwrite 32 p 64 64
64 lseek 32 64 32
32 dup 32
32 dup2 32 32
32 pipe p
32 fcntl 32 32 +
32 ioctl 32 64 +
32 access s 32
32 stat s p
32 lstat s p
32 fstat 32 p
32 chmod s 32
32 fchmod 32 32
32 chown s 32 32
32 mkdir s 32
32 rmdir s
32 unlink s
32 link s s
32 symlink s s
64 readlink s s 64
32 chdir s
64 getcwd s 64
64 opendir s
64 readdir p
32 closedir p
32 ftruncate 32 64
32 fsync 32
32 flock 32 32
32 isatty 32
32 fork
32 vfork
32 execve s p p
32 execv s p
32 execvp s p
32 execl s s +
32 execlp s s +
32 posix_spawn p s p p p p
32 wait p
32 waitpid 32 p 32
32 kill 32 32
32 raise 32
32 getpid
32 getppid
32 gettid
32 getuid
32 geteuid
32 getgid
32 getegid
32 setuid 32
32 setgid 32
32 setsid
32 daemon 32 32
32 prctl 32 64 64 64 64
64 ptrace 32 32 p p
64 syscall 64 +
64 signal 32 p
32 sigaction 32 p p
32 sigprocmask 32 p p
32 alarm 32
64 mmap p 64 32 32 32 64
64 mmap64 p 64 32 32 32 64
32 munmap p 64
32 mprotect p 64 32
32 madvise p 64 32
32 mlock p 64
32 msync p 64 32
32 memfd_create s 32
32 shm_open s 32 32
64 sysconf 32
32 getpagesize
64 dlopen s 32
64 dlsym p s
32 dlclose p
64 dlerror
32 dladdr p p
32 pthread_create p p p p
32 pthread_join 64 p
32 pthread_detach 64
0 pthread_exit p
64 pthread_self
32 pthread_mutex_init p p
32 pthread_mutex_lock p
32 pthread_mutex_unlock p
32 pthread_mutex_destroy p
32 pthread_cond_wait p p
32 pthread_cond_signal p
32 socket 32 32 32
32 connect 32 p 32
32 bind 32 p 32
32 listen 32 32
32 accept 32 p p
64 send 32 p 64 32
64 recv 32 p 64 32
64 sendto 32 p 64 32 p 32
64 recvfrom 32 p 64 32 p p
32 shutdown 32 32
32 setsockopt 32 32 32 p 32
32 getsockopt 32 32 32 p p
32 getsockname 32 p p
32 getpeername 32 p p
32 getaddrinfo s s p p
0 freeaddrinfo p
64 gethostbyname s
32 gethostname s 64
32 inet_addr s
64 inet_ntoa 32
32 inet_pton 32 s p
64 inet_ntop 32 p s 32
16 htons 16
16 ntohs 16
32 htonl 32
32 ntohl 32
32 select 32 p p p p
32 poll p 64 32
32 epoll_create1 32
32 epoll_ctl 32 32 32 p
32 epoll_wait 32 p 32 32
64 __errno_location
64 __error
0 __stack_chk_fail
32 __libc_start_main p 32 p p p p p
32 __cxa_atexit p p p
0 __cxa_finalize p
32 uname p
32 getrlimit 32 p
32 setrlimit 32 p
32 sysinfo p
64 getauxval 64
64 getpwuid 32
64 getlogin
32 sysctl p 32 p p p 64
32 sysctlbyname s p p p 64
32 csops 32 32 p 64
0 ExitProcess 32
0 ExitThread 32
32 TerminateProcess p 32
64 GetCurrentProcess
32 GetCurrentProcessId
64 GetCurrentThread
32 GetCurrentThreadId
64 GetModuleHandleA s
64 GetModuleHandleW w
32 GetModuleHandleExA 32 s p
32 GetModuleHandleExW 32 w p
32 GetModuleFileNameA p s 32
32 GetModuleFileNameW p w 32
64 GetProcAddress p s
64 LoadLibraryA s
64 LoadLibraryW w
64 LoadLibraryExA s p 32
64 LoadLibraryExW w p 32
32 FreeLibrary p
64 VirtualAlloc p 64 32 32
64 VirtualAllocEx p p 64 32 32
32 VirtualFree p 64 32
32 VirtualFreeEx p p 64 32
32 VirtualProtect p 64 32 p
32 VirtualProtectEx p p 64 32 p
64 VirtualQuery p p 64
64 VirtualQueryEx p p p 64
64 GetProcessHeap
64 HeapCreate 32 64 64
64 HeapAlloc p 32 64
64 HeapReAlloc p 32 p 64
32 HeapFree p 32 p
64 LocalAlloc 32 64
64 LocalFree p
64 GlobalAlloc 32 64
64 GlobalLock p
32 GlobalUnlock p
64 GlobalFree p
32 GetLastError
0 SetLastError 32
64 SetUnhandledExceptionFilter p
32 UnhandledExceptionFilter p
64 AddVectoredExceptionHandler 32 p
0 RaiseException 32 32 32 p
32 IsDebuggerPresent
32 CheckRemoteDebuggerPresent p p
0 OutputDebugStringA s
0 OutputDebugStringW w
0 DebugBreak
0 Sleep 32
32 SleepEx 32 32
32 GetTickCount
64 GetTickCount64
32 QueryPerformanceCounter p
32 QueryPerformanceFrequency p
0 GetSystemTime p
0 GetLocalTime p
0 GetSystemTimeAsFileTime p
0 GetSystemInfo p
0 GetNativeSystemInfo p
0 GetStartupInfoA p
0 GetStartupInfoW p
32 GetVersionExA p
32 GetVersionExW p
32 GetVersion
64 GetCommandLineA
64 GetCommandLineW
64 GetStdHandle 32
32 WriteConsoleA p s 32 p p
32 WriteConsoleW p w 32 p p
64 CreateFileA s 32 32 p 32 32 p
64 CreateFileW w 32 32 p 32 32 p
32 ReadFile p p 32 p p
32 WriteFile p p 32 p p
32 CloseHandle p
32 GetFileSize p p
32 GetFileSizeEx p p
32 SetFilePointer p 32 p 32
32 SetFilePointerEx p 64 p 32
32 SetEndOfFile p
32 FlushFileBuffers p
32 DeleteFileA s
32 DeleteFileW w
32 CopyFileA s s 32
32 CopyFileW w w 32
32 MoveFileA s s
32 MoveFileW w w
32 MoveFileExA s s 32
32 MoveFileExW w w 32
32 CreateDirectoryA s p
32 CreateDirectoryW w p
32 RemoveDirectoryA s
32 RemoveDirectoryW w
32 GetFileAttributesA s
32 GetFileAttributesW w
32 SetFileAttributesA s 32
32 SetFileAttributesW w 32
64 FindFirstFileA s p
64 FindFirstFileW w p
32 FindNextFileA p p
32 FindNextFileW p p
32 FindClose p
32 GetTempPathA 32 s
32 GetTempPathW 32 w
32 GetTempFileNameA s s 32 s
32 GetTempFileNameW w w 32 w
32 GetSystemDirectoryA s 32
32 GetSystemDirectoryW w 32
32 GetWindowsDirectoryA s 32
32 GetWindowsDirectoryW w 32
32 GetCurrentDirectoryA 32 s
32 GetCurrentDirectoryW 32 w
32 GetEnvironmentVariableA s s 32
32 GetEnvironmentVariableW w w 32
32 SetEnvironmentVariableA s s
32 SetEnvironmentVariableW w w
32 ExpandEnvironmentStringsA s s 32
32 ExpandEnvironmentStringsW w w 32
32 GetLogicalDrives
32 GetDriveTypeA s
32 GetDriveTypeW w
32 GetVolumeInformationA s s 32 p p p s 32
32 GetVolumeInformationW w w 32 p p p w 32
32 GetDiskFreeSpaceExA s p p p
32 GetDiskFreeSpaceExW w p p p
64 CreateFileMappingA p p 32 32 32 s
64 CreateFileMappingW p p 32 32 32 w
64 OpenFileMappingA 32 32 s
64 OpenFileMappingW 32 32 w
64 MapViewOfFile p 32 32 32 64
32 UnmapViewOfFile p
32 CreatePipe p p p 32
32 DeviceIoControl p 32 p 32 p 32 p p
32 CreateProcessA s s p p 32 32 p s p p
32 CreateProcessW w w p p 32 32 p w p p
32 WinExec s 32
64 OpenProcess 32 32 32
32 GetExitCodeProcess p p
32 ReadProcessMemory p p p 64 p
32 WriteProcessMemory p p p 64 p
64 CreateThread p 64 p p 32 p
64 CreateRemoteThread p p 64 p p 32 p
64 OpenThread 32 32 32
32 SuspendThread p
32 ResumeThread p
32 GetThreadContext p p
32 SetThreadContext p p
32 TerminateThread p 32
32 QueueUserAPC p p 64
32 WaitForSingleObject p 32
32 WaitForMultipleObjects 32 p 32 32
64 CreateMutexA p 32 s
64 CreateMutexW p 32 w
64 OpenMutexA 32 32 s
64 OpenMutexW 32 32 w
32 ReleaseMutex p
64 CreateEventA p 32 32 s
64 CreateEventW p 32 32 w
32 SetEvent p
32 ResetEvent p
0 InitializeCriticalSection p
0 EnterCriticalSection p
0 LeaveCriticalSection p
0 DeleteCriticalSection p
32 TlsAlloc
64 TlsGetValue 32
32 TlsSetValue 32 p
32 TlsFree 32
64 CreateToolhelp32Snapshot 32 32
32 Process32First p p
32 Process32Next p p
32 Process32FirstW p p
32 Process32NextW p p
32 Module32First p p
32 Module32Next p p
32 Module32FirstW p p
32 Module32NextW p p
32 Thread32First p p
32 Thread32Next p p
32 GetComputerNameA s p
32 GetComputerNameW w p
32 GetUserNameA s p
32 GetUserNameW w p
32 MultiByteToWideChar 32 32 s 32 w 32
32 WideCharToMultiByte 32 32 w 32 s 32 s p
32 lstrlenA s
32 lstrlenW w
64 lstrcpyA s s
64 lstrcpyW w w
64 lstrcatA s s
64 lstrcatW w w
32 lstrcmpA s s
32 lstrcmpW w w
32 lstrcmpiA s s
32 lstrcmpiW w w
32 wsprintfA s s +
32 wsprintfW w w +
64 FindResourceA p s s
64 FindResourceW p w w
64 LoadResource p p
64 LockResource p
32 SizeofResource p p
0 FatalAppExitA 32 s
0 InitializeSListHead p
32 IsProcessorFeaturePresent 32
0 RtlCaptureContext p
64 RtlLookupFunctionEntry 64 p p
64 RtlVirtualUnwind 32 64 64 p p p p p
0 RtlMoveMemory p p 64
0 RtlZeroMemory p 64
32 IsWow64Process p p
32 RegOpenKeyExA p s 32 32 p
32 RegOpenKeyExW p w 32 32 p
32 RegCreateKeyExA p s 32 s 32 32 p p p
32 RegCreateKeyExW p w 32 w 32 32 p p p
32 RegQueryValueExA p s p p p p
32 RegQueryValueExW p w p p p p
32 RegSetValueExA p s 32 32 p 32
32 RegSetValueExW p w 32 32 p 32
32 RegDeleteValueA p s
32 RegDeleteValueW p w
32 RegDeleteKeyA p s
32 RegDeleteKeyW p w
32 RegCloseKey p
32 OpenProcessToken p 32 p
32 LookupPrivilegeValueA s s p
32 LookupPrivilegeValueW w w p
32 AdjustTokenPrivileges p 32 p 32 p p
32 GetTokenInformation p 32 p 32 p
64 OpenSCManagerA s s 32
64 OpenSCManagerW w w 32
64 OpenServiceA p s 32
64 OpenServiceW p w 32
32 StartServiceA p 32 p
32 StartServiceW p 32 p
32 ControlService p 32 p
32 DeleteService p
32 CloseServiceHandle p
32 CryptAcquireContextA p s s 32 32
32 CryptAcquireContextW p w w 32 32
32 CryptReleaseContext 64 32
32 CryptGenRandom 64 32 p
32 CryptCreateHash 64 32 64 32 p
32 CryptHashData 64 p 32 32
32 CryptGetHashParam 64 32 p p 32
32 CryptDestroyHash 64
32 CryptDeriveKey 64 32 64 32 p
32 CryptImportKey 64 p 32 64 32 p
32 CryptEncrypt 64 64 32 32 p p 32
32 CryptDecrypt 64 64 32 32 p p
32 CryptDestroyKey 64
32 CryptUnprotectData p p p p p 32 p
32 CryptProtectData p w p p p 32 p
32 CryptStringToBinaryA s 32 32 p p p p
32 CryptBinaryToStringA p 32 32 s p
32 BCryptOpenAlgorithmProvider p w w 32
32 BCryptGenRandom p p 32 32
32 BCryptCloseAlgorithmProvider p 32
64 ShellExecuteA p s s s s 32
64 ShellExecuteW p w w w w 32
32 SHGetFolderPathA p 32 p 32 s
32 SHGetFolderPathW p 32 p 32 w
32 MessageBoxA p s s 32
32 MessageBoxW p w w 32
64 FindWindowA s s
64 FindWindowW w w
64 GetForegroundWindow
64 GetDesktopWindow
32 GetWindowTextA p s 32
32 GetWindowTextW p w 32
32 GetWindowThreadProcessId p p
32 ShowWindow p 32
16 GetAsyncKeyState 32
16 GetKeyState 32
32 GetKeyboardState p
64 SetWindowsHookExA 32 p p 32
64 SetWindowsHookExW 32 p p 32
64 CallNextHookEx p 32 64 64
32 UnhookWindowsHookEx p
64 GetDC p
32 ReleaseDC p p
32 GetSystemMetrics 32
32 GetCursorPos p
32 OpenClipboard p
32 CloseClipboard
64 GetClipboardData 32
64 SetClipboardData 32 p
32 EmptyClipboard
32 GetMessageA p p 32 32
32 GetMessageW p p 32 32
32 TranslateMessage p
64 DispatchMessageA p
64 DispatchMessageW p
0 PostQuitMessage 32
64 DefWindowProcA p 32 64 64
64 DefWindowProcW p 32 64 64
32 WSAStartup 16 p
32 WSACleanup
32 WSAGetLastError
64 WSASocketA 32 32 32 p 32 32
64 WSASocketW 32 32 32 p 32 32
32 closesocket 64
32 ioctlsocket 64 32 p
64 InternetOpenA s 32 s s 32
64 InternetOpenW w 32 w w 32
64 InternetOpenUrlA p s s 32 32 64
64 InternetOpenUrlW p w w 32 32 64
64 InternetConnectA p s 16 s s 32 32 64
64 InternetConnectW p w 16 w w 32 32 64
64 HttpOpenRequestA p s s s s p 32 64
64 HttpOpenRequestW p w w w w p 32 64
32 HttpSendRequestA p s 32 p 32
32 HttpSendRequestW p w 32 p 32
32 InternetReadFile p p 32 p
32 InternetCloseHandle p
64 WinHttpOpen w 32 w w 32
64 WinHttpConnect p w 16 32
64 WinHttpOpenRequest p w w w w p 32
32 WinHttpSendRequest p w 32 p 32 32 64
32 WinHttpReceiveResponse p p
32 WinHttpReadData p p 32 p
32 WinHttpCloseHandle p
32 URLDownloadToFileA p s s 32 p
32 URLDownloadToFileW p w w 32 p
32 CoInitialize p
32 CoInitializeEx p 32
0 CoUninitialize
32 CoCreateInstance p p 32 p p
32 NtQueryInformationProcess p 32 p 32 p
32 NtQuerySystemInformation 32 p 32 p
32 NtSetInformationThread p 32 p 32
32 NtAllocateVirtualMemory p p 64 p 32 32
32 NtProtectVirtualMemory p p p 32 p
32 NtReadVirtualMemory p p p 64 p
32 NtWriteVirtualMemory p p p 64 p
32 NtUnmapViewOfSection p p
32 NtClose p
32 NtDelayExecution 8 p
32 NtTerminateProcess p 32
32 RtlGetVersion p
32 LdrLoadDll p p p p
32 LdrGetProcedureAddress p p 32 p
";

/// Those of them that are different on Windows, where a `long` has 32 bits, a `wchar_t` 16 and a socket 64.
const WINDOWS: &str = "
32 fseek p 32 32
32 ftell p
32 strtol s p 32
32 strtoul s p 32
32 atol s
32 clock
64 wcslen w
64 wcscpy w w
64 wcscat w w
32 wcscmp w w
64 wcschr w 16
64 wcsstr w w
32 read 32 p 32
32 write 32 p 32
32 lseek 32 32 32
32 mkdir s
64 getcwd s 32
64 socket 32 32 32
32 connect 64 p 32
32 bind 64 p 32
32 listen 64 32
64 accept 64 p p
32 send 64 p 32 32
32 recv 64 p 32 32
32 sendto 64 p 32 32 p 32
32 recvfrom 64 p 32 32 p p
32 shutdown 64 32
32 setsockopt 64 32 32 p 32
32 getsockopt 64 32 32 p p
32 getsockname 64 p p
32 getpeername 64 p p
32 gethostname s 32
64 inet_ntop 32 p s 64
";

type Table = LazyLock<HashMap<&'static str, Shape>>;
static ALL: Table = LazyLock::new(|| KNOWN.lines().filter_map(line).collect());
static ON_WINDOWS: Table = LazyLock::new(|| WINDOWS.lines().filter_map(line).collect());

fn line(l: &str) -> Option<(&str, Shape)> {
    let mut words = l.split_ascii_whitespace();
    let result: Width = words.next()?.parse().ok()?;
    let name = words.next()?;
    let mut shape = Shape { result, ..Shape::default() };
    for w in words {
        shape.arguments.push(match w {
            "s" => Kind::Pointer(1),
            "w" => Kind::Pointer(2),
            "p" => Kind::Address,
            "+" => {
                shape.more = true;
                break;
            }
            n => Kind::Number(n.parse().ok()?),
        });
    }
    Some((name, shape))
}

/// What is known of a function that a file with this calling convention takes from outside.
pub fn known(name: &str, abi: Abi) -> Option<Shape> {
    // Mach-O writes `_puts`, ELF `puts@GLIBC_2.2.5`, and Windows `_read` for what others call `read`.
    let name = name.split('@').next()?;
    let find = |name: &str| ON_WINDOWS.get(name).filter(|_| abi == Abi::Windows).or_else(|| ALL.get(name));
    find(name).or_else(|| find(name.strip_prefix('_')?)).cloned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_line_is_read() {
        let lines = |t: &'static str| -> Vec<&str> { t.lines().filter(|l| !l.is_empty()).collect() };
        let names = |t| {
            let mut names: Vec<&str> = lines(t).iter().filter_map(|l| Some(line(l)?.0)).collect();
            assert_eq!(names.len(), lines(t).len());
            names.sort_unstable();
            assert!(names.windows(2).all(|n| n[0] != n[1]), "one of them is there twice");
            names
        };
        let all = names(KNOWN);
        for name in names(WINDOWS) {
            assert!(all.contains(&name), "{name}");
            assert_ne!(known(name, Abi::Windows), known(name, Abi::SysV), "{name}");
        }
        for l in lines(KNOWN).into_iter().chain(lines(WINDOWS)) {
            let shape = line(l).unwrap().1;
            assert_eq!(shape.arguments.len() + usize::from(shape.more) + 2, l.split(' ').count(), "{l}");
            let bits = |k: &Kind| !matches!(k, Kind::Number(w) if ![8, 16, 32, 64].contains(w));
            assert!(shape.arguments.iter().all(bits) && [0, 8, 16, 32, 64].contains(&shape.result), "{l}");
        }
    }

    #[test]
    fn names_as_files_have_them() {
        for name in ["puts", "_puts", "puts@GLIBC_2.2.5"] {
            assert_eq!(known(name, Abi::SysV).unwrap().arguments, [Kind::Pointer(1)], "{name}");
        }
        assert!(known("printf", Abi::SysV).unwrap().more);
        assert_eq!(known("_exit", Abi::SysV).unwrap().result, 0);
        assert_eq!(known("sub_1000", Abi::SysV), None);
        let read = |abi| known("_read", abi).unwrap().arguments[2];
        assert_eq!((read(Abi::SysV), read(Abi::Windows)), (Kind::Number(64), Kind::Number(32)));
        assert_eq!(known("", Abi::Windows), None);
    }
}
