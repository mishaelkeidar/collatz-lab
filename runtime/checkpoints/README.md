# Checkpoints

Versioned checkpoint formats and their compatibility/recovery contracts.

- Native search checkpoint v2: `src/search.c`
- Contract and format details: [checkpoint-format.md](../../docs/checkpoint-format.md)
- Historical five-integer `data/search_checkpoint.txt` remains a supported compatibility input. The committed file is not rewritten by CI or by this change.

Writes use a same-directory temporary file, file synchronization, and atomic replacement. Invalid or incompatible state is rejected rather than silently reset. The checksum detects accidental corruption only; it is not cryptographic authentication or mathematical evidence.
