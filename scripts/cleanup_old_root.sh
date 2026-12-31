#!/usr/bin/env bash
# Remove the pre-reorganization copies at the repository root (and the old
# audit_bridge_2026-12-30/ directory) after the reorganized copies under
# reports/, experiments/, src/ and data/ have been uploaded to GitHub.
# Run from the repository root (the reorganize-cleanup workflow does).
# Every replacement is verified to exist AND match the old file byte-for-byte
# before anything is staged; already-absent old paths are skipped, so reruns are safe.
set -euo pipefail

PAIRS=(
  "ARCHITECTURE_AUDIT_2026-12-30.md:reports/ARCHITECTURE_AUDIT_2026-12-30.md"
  "adversarial_fingerprint_2026-12-29.py:experiments/adversarial_fingerprint_2026-12-29.py"
  "adversarial_memory_2026-12-29.py:experiments/adversarial_memory_2026-12-29.py"
  "adversarial_tail_2026-12-29.py:experiments/adversarial_tail_2026-12-29.py"
  "audit_bridge_2026-12-30/Audit.lean:reports/audit_bridge_2026-12-30/Audit.lean"
  "audit_bridge_2026-12-30/Audit_output.txt:reports/audit_bridge_2026-12-30/Audit_output.txt"
  "audit_bridge_2026-12-30/audit_controls.py:reports/audit_bridge_2026-12-30/audit_controls.py"
  "cegis_potential.py:experiments/cegis_potential.py"
  "cegis_potential_results.json:data/cegis_potential_results.json"
  "collatz.py:src/collatz.py"
  "cycle_check.py:src/cycle_check.py"
  "cyclic_experiment.py:experiments/cyclic_experiment.py"
  "cyclic_experiment_results.txt:data/cyclic_experiment_results.txt"
  "fourier_test_2026-12-30.py:experiments/fourier_test_2026-12-30.py"
  "fourier_test_2026-12-30.txt:data/fourier_test_2026-12-30.txt"
  "literature_50_2026-12-30.md:reports/literature_50_2026-12-30.md"
  "residue_descent.py:experiments/residue_descent.py"
  "search.c:src/search.c"
  "search_checkpoint.txt:data/search_checkpoint.txt"
  "trackA_2026-12-29_1400.md:reports/track-a/trackA_2026-12-29_1400.md"
  "trackA_2026-12-29_2000.md:reports/track-a/trackA_2026-12-29_2000.md"
  "trackA_2026-12-29_2000.py:experiments/track-a/trackA_2026-12-29_2000.py"
  "trackA_2026-12-29_am.md:reports/track-a/trackA_2026-12-29_am.md"
  "trackA_2026-12-29_explore.md:reports/track-a/trackA_2026-12-29_explore.md"
  "trackA_2026-12-29_explore.py:experiments/track-a/trackA_2026-12-29_explore.py"
  "trackA_2026-12-29_extra.md:reports/track-a/trackA_2026-12-29_extra.md"
  "trackA_2026-12-29_extra10.md:reports/track-a/trackA_2026-12-29_extra10.md"
  "trackA_2026-12-29_extra10.py:experiments/track-a/trackA_2026-12-29_extra10.py"
  "trackA_2026-12-29_extra11.md:reports/track-a/trackA_2026-12-29_extra11.md"
  "trackA_2026-12-29_extra2.md:reports/track-a/trackA_2026-12-29_extra2.md"
  "trackA_2026-12-29_extra3.md:reports/track-a/trackA_2026-12-29_extra3.md"
  "trackA_2026-12-29_extra4.md:reports/track-a/trackA_2026-12-29_extra4.md"
  "trackA_2026-12-29_extra4.py:experiments/track-a/trackA_2026-12-29_extra4.py"
  "trackA_2026-12-29_extra5.md:reports/track-a/trackA_2026-12-29_extra5.md"
  "trackA_2026-12-29_extra5.py:experiments/track-a/trackA_2026-12-29_extra5.py"
  "trackA_2026-12-29_extra6.md:reports/track-a/trackA_2026-12-29_extra6.md"
  "trackA_2026-12-29_extra6.py:experiments/track-a/trackA_2026-12-29_extra6.py"
  "trackA_2026-12-29_extra7.md:reports/track-a/trackA_2026-12-29_extra7.md"
  "trackA_2026-12-29_midday.md:reports/track-a/trackA_2026-12-29_midday.md"
  "trackA_2026-12-29_midday2.md:reports/track-a/trackA_2026-12-29_midday2.md"
  "trackA_binary_2026-12-29.md:reports/track-a/trackA_binary_2026-12-29.md"
  "trackA_binary_2026-12-29.py:experiments/track-a/trackA_binary_2026-12-29.py"
  "trackA_bitmetrics_2026-12-29.md:reports/track-a/trackA_bitmetrics_2026-12-29.md"
  "trackA_bitmetrics_2026-12-29.py:experiments/track-a/trackA_bitmetrics_2026-12-29.py"
  "trackA_bridge_2026-12-30_0800.md:reports/track-a/trackA_bridge_2026-12-30_0800.md"
  "trackA_carry_2026-12-30.md:reports/track-a/trackA_carry_2026-12-30.md"
  "trackA_carry_2026-12-30.py:experiments/track-a/trackA_carry_2026-12-30.py"
  "trackA_cf.py:experiments/track-a/trackA_cf.py"
  "trackA_coalescence_2026-12-29.c:experiments/track-a/trackA_coalescence_2026-12-29.c"
  "trackA_coalescence_2026-12-29.md:reports/track-a/trackA_coalescence_2026-12-29.md"
  "trackA_coalescence_checks_2026-12-29.py:experiments/track-a/trackA_coalescence_checks_2026-12-29.py"
  "trackA_continuation_2026-12-30.md:reports/track-a/trackA_continuation_2026-12-30.md"
  "trackA_continuation_2026-12-30.py:experiments/track-a/trackA_continuation_2026-12-30.py"
  "trackA_cycle_extend.c:experiments/track-a/trackA_cycle_extend.c"
  "trackA_deepen_2026-12-30.md:reports/track-a/trackA_deepen_2026-12-30.md"
  "trackA_deepen_2026-12-30.py:experiments/track-a/trackA_deepen_2026-12-30.py"
  "trackA_fingerprint_2026-12-29.md:reports/track-a/trackA_fingerprint_2026-12-29.md"
  "trackA_fingerprint_2026-12-29.py:experiments/track-a/trackA_fingerprint_2026-12-29.py"
  "trackA_kq_2026-12-30.md:reports/track-a/trackA_kq_2026-12-30.md"
  "trackA_kq_2026-12-30.py:experiments/track-a/trackA_kq_2026-12-30.py"
  "trackA_kqrepro_2026-12-30.md:reports/track-a/trackA_kqrepro_2026-12-30.md"
  "trackA_kqrepro_2026-12-30.py:experiments/track-a/trackA_kqrepro_2026-12-30.py"
  "trackA_notes.md:reports/track-a/trackA_notes.md"
  "trackA_predverif_2026-12-30.md:reports/track-a/trackA_predverif_2026-12-30.md"
  "trackA_rigorous_2026-12-29_am.py:experiments/track-a/trackA_rigorous_2026-12-29_am.py"
  "trackA_rigorous_2026-12-29_extra.py:experiments/track-a/trackA_rigorous_2026-12-29_extra.py"
  "trackA_rotation_2026-12-29.md:reports/track-a/trackA_rotation_2026-12-29.md"
  "trackA_rotation_2026-12-29.py:experiments/track-a/trackA_rotation_2026-12-29.py"
  "trackA_signature_2026-12-30.md:reports/track-a/trackA_signature_2026-12-30.md"
  "trackA_signature_2026-12-30.py:experiments/track-a/trackA_signature_2026-12-30.py"
  "trackA_untried16_2026-12-30.md:reports/track-a/trackA_untried16_2026-12-30.md"
  "trackA_untried16_2026-12-30.py:experiments/track-a/trackA_untried16_2026-12-30.py"
  "trackB_2026-12-29_1400.md:reports/track-b/trackB_2026-12-29_1400.md"
  "trackB_2026-12-29_1400.py:experiments/track-b/trackB_2026-12-29_1400.py"
  "trackB_2026-12-29_2000.md:reports/track-b/trackB_2026-12-29_2000.md"
  "trackB_2026-12-29_2000.py:experiments/track-b/trackB_2026-12-29_2000.py"
  "trackB_2026-12-29_2000_results.json:data/trackB_2026-12-29_2000_results.json"
  "trackB_2026-12-29_am.md:reports/track-b/trackB_2026-12-29_am.md"
  "trackB_2026-12-29_explore.md:reports/track-b/trackB_2026-12-29_explore.md"
  "trackB_2026-12-29_explore.py:experiments/track-b/trackB_2026-12-29_explore.py"
  "trackB_2026-12-29_extra.md:reports/track-b/trackB_2026-12-29_extra.md"
  "trackB_2026-12-29_extra10.md:reports/track-b/trackB_2026-12-29_extra10.md"
  "trackB_2026-12-29_extra10.py:experiments/track-b/trackB_2026-12-29_extra10.py"
  "trackB_2026-12-29_extra11.md:reports/track-b/trackB_2026-12-29_extra11.md"
  "trackB_2026-12-29_extra11.py:experiments/track-b/trackB_2026-12-29_extra11.py"
  "trackB_2026-12-29_extra2.md:reports/track-b/trackB_2026-12-29_extra2.md"
  "trackB_2026-12-29_extra3.md:reports/track-b/trackB_2026-12-29_extra3.md"
  "trackB_2026-12-29_extra4.md:reports/track-b/trackB_2026-12-29_extra4.md"
  "trackB_2026-12-29_extra5.md:reports/track-b/trackB_2026-12-29_extra5.md"
  "trackB_2026-12-29_extra6.md:reports/track-b/trackB_2026-12-29_extra6.md"
  "trackB_2026-12-29_extra6.py:experiments/track-b/trackB_2026-12-29_extra6.py"
  "trackB_2026-12-29_extra7.md:reports/track-b/trackB_2026-12-29_extra7.md"
  "trackB_2026-12-29_extra7.py:experiments/track-b/trackB_2026-12-29_extra7.py"
  "trackB_2026-12-29_midday.md:reports/track-b/trackB_2026-12-29_midday.md"
  "trackB_2026-12-29_midday.py:experiments/track-b/trackB_2026-12-29_midday.py"
  "trackB_2026-12-29_midday2.md:reports/track-b/trackB_2026-12-29_midday2.md"
  "trackB_2026-12-29_midday2.py:experiments/track-b/trackB_2026-12-29_midday2.py"
  "trackB_audit_2026-12-30.md:reports/track-b/trackB_audit_2026-12-30.md"
  "trackB_bitruns_2026-12-29.md:reports/track-b/trackB_bitruns_2026-12-29.md"
  "trackB_bitruns_2026-12-29.py:experiments/track-b/trackB_bitruns_2026-12-29.py"
  "trackB_boundaries_2026-12-29.md:reports/track-b/trackB_boundaries_2026-12-29.md"
  "trackB_boundaries_2026-12-29.py:experiments/track-b/trackB_boundaries_2026-12-29.py"
  "trackB_bridge_2026-12-30_0800.md:reports/track-b/trackB_bridge_2026-12-30_0800.md"
  "trackB_bridge_2026-12-30_0800.py:experiments/track-b/trackB_bridge_2026-12-30_0800.py"
  "trackB_c2_2026-12-29_extra4.py:experiments/track-b/trackB_c2_2026-12-29_extra4.py"
  "trackB_correction_2026-12-29_extra3.py:experiments/track-b/trackB_correction_2026-12-29_extra3.py"
  "trackB_deepen_2026-12-30.md:reports/track-b/trackB_deepen_2026-12-30.md"
  "trackB_deepen_2026-12-30.py:experiments/track-b/trackB_deepen_2026-12-30.py"
  "trackB_dp_2026-12-29_extra5.py:experiments/track-b/trackB_dp_2026-12-29_extra5.py"
  "trackB_extra5chains_2026-12-30.py:experiments/track-b/trackB_extra5chains_2026-12-30.py"
  "trackB_kqlean_2026-12-30.md:reports/track-b/trackB_kqlean_2026-12-30.md"
  "trackB_memory_2026-12-29.md:reports/track-b/trackB_memory_2026-12-29.md"
  "trackB_memory_2026-12-29.py:experiments/track-b/trackB_memory_2026-12-29.py"
  "trackB_memory_2026-12-29_results.json:data/trackB_memory_2026-12-29_results.json"
  "trackB_mlocchain_2026-12-30.md:reports/track-b/trackB_mlocchain_2026-12-30.md"
  "trackB_run2run.py:experiments/track-b/trackB_run2run.py"
  "trackB_runs.py:experiments/track-b/trackB_runs.py"
  "trackB_signature_2026-12-30.md:reports/track-b/trackB_signature_2026-12-30.md"
  "trackB_signature_2026-12-30.py:experiments/track-b/trackB_signature_2026-12-30.py"
  "trackB_smt_2026-12-30.md:reports/track-b/trackB_smt_2026-12-30.md"
  "trackB_smt_2026-12-30.py:experiments/track-b/trackB_smt_2026-12-30.py"
  "trackB_tail_2026-12-29_extra.py:experiments/track-b/trackB_tail_2026-12-29_extra.py"
  "trackB_tau_2026-12-29_extra2.py:experiments/track-b/trackB_tau_2026-12-29_extra2.py"
  "trackB_transition_graph_2026-12-29.md:reports/track-b/trackB_transition_graph_2026-12-29.md"
  "trackB_transition_graph_2026-12-29.py:experiments/track-b/trackB_transition_graph_2026-12-29.py"
  "trackB_untried16_2026-12-30.md:reports/track-b/trackB_untried16_2026-12-30.md"
  "trackB_untried16_2026-12-30.py:experiments/track-b/trackB_untried16_2026-12-30.py"
  "trackB_verifconv_2026-12-30.md:reports/track-b/trackB_verifconv_2026-12-30.md"
  "trackC_2026-12-29_1400.md:reports/track-c/trackC_2026-12-29_1400.md"
  "trackC_2026-12-29_2000.md:reports/track-c/trackC_2026-12-29_2000.md"
  "trackC_2026-12-29_am.md:reports/track-c/trackC_2026-12-29_am.md"
  "trackC_2026-12-29_explore.md:reports/track-c/trackC_2026-12-29_explore.md"
  "trackC_2026-12-29_explore.py:experiments/track-c/trackC_2026-12-29_explore.py"
  "trackC_2026-12-29_extra.md:reports/track-c/trackC_2026-12-29_extra.md"
  "trackC_2026-12-29_extra10.md:reports/track-c/trackC_2026-12-29_extra10.md"
  "trackC_2026-12-29_extra10.py:experiments/track-c/trackC_2026-12-29_extra10.py"
  "trackC_2026-12-29_extra11.md:reports/track-c/trackC_2026-12-29_extra11.md"
  "trackC_2026-12-29_extra2.md:reports/track-c/trackC_2026-12-29_extra2.md"
  "trackC_2026-12-29_extra3.md:reports/track-c/trackC_2026-12-29_extra3.md"
  "trackC_2026-12-29_extra4.md:reports/track-c/trackC_2026-12-29_extra4.md"
  "trackC_2026-12-29_extra5.md:reports/track-c/trackC_2026-12-29_extra5.md"
  "trackC_2026-12-29_extra6.md:reports/track-c/trackC_2026-12-29_extra6.md"
  "trackC_2026-12-29_extra7.md:reports/track-c/trackC_2026-12-29_extra7.md"
  "trackC_audit_2026-12-30.md:reports/track-c/trackC_audit_2026-12-30.md"
  "trackC_automaton_2026-12-30.md:reports/track-c/trackC_automaton_2026-12-30.md"
  "trackC_automaton_2026-12-30.py:experiments/track-c/trackC_automaton_2026-12-30.py"
  "trackC_bitlaw_2026-12-29.md:reports/track-c/trackC_bitlaw_2026-12-29.md"
  "trackC_bitlaw_2026-12-29.py:experiments/track-c/trackC_bitlaw_2026-12-29.py"
  "trackC_bitlaw_2026-12-29_results.json:data/trackC_bitlaw_2026-12-29_results.json"
  "trackC_bridge_2026-12-30_0800.md:reports/track-c/trackC_bridge_2026-12-30_0800.md"
  "trackC_bridgeaudit_2026-12-30.md:reports/track-c/trackC_bridgeaudit_2026-12-30.md"
  "trackC_compression_2026-12-29.md:reports/track-c/trackC_compression_2026-12-29.md"
  "trackC_compression_2026-12-29.py:experiments/track-c/trackC_compression_2026-12-29.py"
  "trackC_cycle_bound_certificate.py:experiments/track-c/trackC_cycle_bound_certificate.py"
  "trackC_cycle_bound_formalization.md:reports/track-c/trackC_cycle_bound_formalization.md"
  "trackC_deepen_2026-12-30.md:reports/track-c/trackC_deepen_2026-12-30.md"
  "trackC_deepen_2026-12-30.py:experiments/track-c/trackC_deepen_2026-12-30.py"
  "trackC_entropy_2026-12-29.md:reports/track-c/trackC_entropy_2026-12-29.md"
  "trackC_entropy_2026-12-29.py:experiments/track-c/trackC_entropy_2026-12-29.py"
  "trackC_escape_2026-12-30.md:reports/track-c/trackC_escape_2026-12-30.md"
  "trackC_escape_2026-12-30.py:experiments/track-c/trackC_escape_2026-12-30.py"
  "trackC_extra5audit_2026-12-30.md:reports/track-c/trackC_extra5audit_2026-12-30.md"
  "trackC_extra5audit_2026-12-30.py:experiments/track-c/trackC_extra5audit_2026-12-30.py"
  "trackC_signature_2026-12-30.md:reports/track-c/trackC_signature_2026-12-30.md"
  "trackC_signature_2026-12-30.py:experiments/track-c/trackC_signature_2026-12-30.py"
  "trackC_untried16_2026-12-30.md:reports/track-c/trackC_untried16_2026-12-30.md"
  "trackC_untried16_2026-12-30.py:experiments/track-c/trackC_untried16_2026-12-30.py"
  "trackC_wcaudit_2026-12-30.md:reports/track-c/trackC_wcaudit_2026-12-30.md"
  "trackC_wcaudit_2026-12-30.py:experiments/track-c/trackC_wcaudit_2026-12-30.py"
  "triage_50_2026-12-30.md:reports/triage_50_2026-12-30.md"
)

# Preflight every destination and compare every still-present source before
# staging ANY deletion. Existence alone is insufficient: a stale or partial
# copy must never replace the only remaining copy of research data.
problems=0
for pair in "${PAIRS[@]}"; do
  old="${pair%%:*}"
  new="${pair#*:}"

  if [[ ! -f "$new" ]]; then
    echo "MISSING replacement: $new (source: $old)" >&2
    problems=1
    continue
  fi

  if [[ -e "$old" || -L "$old" ]]; then
    if [[ ! -f "$old" ]]; then
      echo "INVALID source (not a regular file): $old" >&2
      problems=1
    elif ! cmp -s -- "$old" "$new"; then
      echo "CONTENT MISMATCH: $old != $new; refusing all deletions." >&2
      problems=1
    fi
  fi
done

if [[ "$problems" -ne 0 ]]; then
  echo "Aborting: replacement preflight failed; nothing deleted or staged." >&2
  exit 1
fi

removed=0
for pair in "${PAIRS[@]}"; do
  old="${pair%%:*}"
  if [[ -f "$old" ]]; then
    git rm -q -- "$old"
    removed=$((removed + 1))
  fi
done

# Drop the old audit_bridge directory if it is now empty.
rmdir audit_bridge_2026-12-30 2>/dev/null || true

echo "cleanup_old_root: removed $removed old file(s); ${#PAIRS[@]} reorganized file(s) verified."
