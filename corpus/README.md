# Samples

All samples are built from `src/` by `make.py`; nothing here comes from elsewhere, and nothing does harm. Network
addresses in them are the ones reserved for examples.

    python3 corpus/make.py            build all
    python3 corpus/make.py --check    build again and compare with bin/

`manifest.json` says for every file its format, source, optimisation and obfuscations, and for every function how often
each obfuscation was applied to it. `src/functions.c` has small functions with a self test that the program runs, so a
broken obfuscation is noticed; `src/suspect.c` has what the triage should find. The same tools give the same bytes; other
versions of clang give other files, for which the tests hold just as well.
