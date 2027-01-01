# Checkpoint format and recovery contract

## Native Collatz search checkpoint

`src/search.c` writes **COLLATZ_CHECKPOINT 2** records. The historical five-integer record remains readable as a compatibility input; the next successful checkpoint write upgrades it to v2. The committed `data/search_checkpoint.txt` is not rewritten by CI or by this change.

The v2 record contains:
- `limit`: upper bound covered by the producing invocation;
- `next_start`: first starting value not yet processed;
- `best_start` / `best_steps`: longest stopping-time record found so far;
- `peak_start` / `peak_value`: largest trajectory value found so far;
- `checksum`: FNV-1a 64-bit integrity check over the exact preceding ASCII payload bytes.

This checksum detects accidental corruption; it is not cryptographic authentication and does not establish mathematical correctness.

## Write and recovery guarantees

1. A checkpoint is serialized to a unique temporary file in the same directory.
2. The temporary file is flushed and synchronized before publication.
3. The completed file replaces the prior checkpoint atomically (`rename` on POSIX; `MoveFileEx` with replace/write-through on Windows).
4. A failed serialization, write, sync, close, or replacement leaves the previous checkpoint path untouched.
5. A malformed, truncated, checksum-invalid, or incompatible checkpoint is rejected. The program never silently resets a corrupt checkpoint to start 1.
6. A checkpoint may be resumed at the same or a larger limit. A smaller limit that falls behind the already completed range is rejected.
7. The legacy five-integer format remains supported, but cannot prove its original requested limit because that field was not recorded.

The checkpoint is operational resume state, not a research result, certificate, or proof. Existing record-holder regression checks remain independent exact-arithmetic checks of the two recorded values, not a re-verification of the full search through `10^10`.

## Scope limitations

- The integrity checksum is non-cryptographic. RunManifest SHA-256 provenance remains the mechanism for content-addressed run artifacts.
- The implementation does not add multi-process locking. Two concurrent processes must not write the same checkpoint path.
- A checkpoint is compatible only with the v2 semantics described here or the explicitly supported legacy five-number format.
- The current committed historical checkpoint remains byte-for-byte unchanged; the first actual write to a user-specified copy upgrades it.
