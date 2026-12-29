# Changelog

## 2026-12-29T14:32:00Z

- Initial release of `oeis-a399724-lean`.
- Added `OEISA399724.lean` (`227` lines, `10,165` bytes, SHA256 `174c23d84be362420e493ab7cb66e4ed07d294edb5e074e1365b1787ffe7d7a0`): standalone zero-import Lean `4.37.1` proof of the mod-12 classification, exact binary twin-prime Goldbach reduction on `n % 12 = 4`, and unconditional proof that finiteness of OEIS A399724 (`formal-conjectures#12851`) implies the Twin Prime Conjecture.
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and all `10/10` exported theorems/helpers strictly within `[propext, Classical.choice, Quot.sound]`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
