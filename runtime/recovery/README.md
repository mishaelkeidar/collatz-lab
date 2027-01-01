# Recovery

Deterministic and auditable resume, rollback, and interrupted-run recovery.

The native Collatz search accepts the historical five-integer checkpoint and the versioned `COLLATZ_CHECKPOINT 2` format. It validates checkpoint state before resuming and rejects malformed, truncated, checksum-invalid, or incompatible records.

The writer publishes a fully synchronized same-directory temporary file through atomic replacement. It does not provide multi-process locking: callers must ensure that only one process writes a given checkpoint path.

See [checkpoint format and recovery contract](../../docs/checkpoint-format.md).
