typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long long u64;

u32 self_test(void);

/* Ends the program with an exit code, each system in its own way. */
#ifdef _WIN32
__declspec(dllimport) void ExitProcess(u32);
#define START void start(void)
#define EXIT(code) ExitProcess(code)
#elif defined(__APPLE__)
#define START int main(void)
#define EXIT(code) return (int)(code)
#else
#define START void _start(void)
#define EXIT(code) __asm__ volatile("syscall" : : "a"(60), "D"(code))
#endif
