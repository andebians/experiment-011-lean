# Records of earlier runs

These files are historical records and are not updated.

| File | Run |
| --- | --- |
| `verify_fresh.log`, `verify_fresh_time.txt` | `verify.sh` on 17 December 2026, starting without compiled project modules |
| `verify_repeat.log` | repeat on the same day with compiled modules |
| `marker_only.log` | first snapshot of the repository, which contained marker rigidity only |
| `verify_2026-12-21.log` | `verify.sh` on 21 December 2026 with 25 instead of 17 names in the axiom report |

Since the runs of 17 December 2026 only `PowerMaps.lean`, `PowerMaps/Audit/Statements.lean` and `verify.sh` have changed. They list eight more names; no definition, statement or proof was changed. The
hashes in the logs can be compared with the files. The finite Python checks have their own log in `checks/logs/`.
