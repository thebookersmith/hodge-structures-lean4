# Audit witnesses

Raw, unedited `lake build` logs capturing the full `#print axioms` output
of `HodgePilot/Tier4.lean`, committed so the axiom-cleanliness claim has
an on-disk witness independent of CI and of any session's self-report.

- `axiom_audit_full_build_2026-07-08_tree-cc0169b.log` — full build of the
  source tree of commit `cc0169b` (identical Lean sources to `c5e5472`,
  which changed only `formalization.yaml`), run locally on Windows,
  2026-07-08 ~00:30 EDT, exit code 0: 731 audited declarations — 727
  reporting exactly `[propext, Classical.choice, Quot.sound]` (some on a
  proper subset) and 4 reporting no axioms; zero `sorryAx` anywhere.

The bullet above documents the *first* log only. This directory now holds ~58
logs; the latest log at HEAD is the current witness:

- `axiom_audit_full_build_2026-07-15_5166.log` — the current witness, run
  2026-07-15: 5,166 audited declarations, each depending on at most
  `[propext, Classical.choice, Quot.sound]` (many on a proper subset); zero
  `sorryAx` anywhere. Supersedes the 731-declaration first log as the
  cleanliness witness at HEAD.

Practice going forward: each integration session re-runs the full build at
the new HEAD and commits the log here before pushing.
