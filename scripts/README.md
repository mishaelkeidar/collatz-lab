# scripts/ — project gates (added 30 Dec 2026, Track B)

| Script | What it does | Runtime |
|---|---|---|
| `check_proof_integrity.py` | The sorryAx gate `lake build` alone doesn't provide: (1) scans all Lean sources with comments/strings stripped for `sorry`/`admit`/`axiom` declarations/`native_decide`/`unsafe`/`sorryAx`; (2) runs `#print axioms` on the 9 headline theorems (m_loc ≥ 93/92 chain incl. the Composition93 assembly, verification conversion, Hercher segment bound + Lemma 9) and requires only `propext`/`Classical.choice`/`Quot.sound`. Needs a built project for part 2; `--skip-lean` runs part 1 only. | seconds (part 1); part 2 dominated by importing the built library |
| `regression_checks.py` | Known-example regressions: 27→111 steps/peak 9232, longest chain ≤1000 is 871→178, `data/search_checkpoint.txt` record holders re-verified exactly, and `src/search.c` compiled warning-free and cross-checked against Python to 10^6 (temp checkpoint; the real one is untouched). | ~10 s |

Both exit non-zero on failure and are wired into `.github/workflows/ci.yml`.
That workflow does not run yet — there is no git remote (30 Dec 2026);
run the scripts locally after `cd collatz-lean && lake build`.

For Track C / future inventory work: the many `track*.py` experiment
scripts under `experiments/` are not covered by these gates (no pinned
requirements, some unseeded randomness — see
`reports/ARCHITECTURE_AUDIT_2026-12-30.md` finding 5). Representative reproducible
ones are listed in the root `README.md` ("שחזור" section).


## Run provenance (opt-in)

`run_manifest.py` provides the v1.1.0 RunManifest writer/verifier. It is deliberately not wired into experiment entry points. See [the contract usage notes](../research/contracts/run-manifest-io.md). The verifier re-hashes repository-local artifacts; external URIs are reported as not checked. It does not authenticate execution or establish proof status.
