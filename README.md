> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a399724-lean

Standalone zero-import Lean `4.37.1` proof of the exact mod-12 reduction, binary twin-prime Goldbach equivalence on `n % 12 = 4`, and unconditional proof that finiteness of [OEIS A399724](https://oeis.org/A399724) ([google-deepmind/formal-conjectures#12851](https://github.com/google-deepmind/formal-conjectures/pull/12851)) implies the Twin Prime Conjecture.

A twin prime pair `(p, p + 2)` contributes `twinVal p := 2 * p + 2`.

## Proved theorems (ALL `n, p, B : Nat`, zero gaps)

1. **`twin_prime_mod6` & `twinVal_mod12`:** Every twin prime satisfies `p = 3` or `(5 <= p /\ p % 6 = 5)`, so `twinVal p = 8` or `(12 <= twinVal p /\ twinVal p % 12 = 0)`.
2. **`sum4_twin_ge_32_and_dvd_4`:** Every sum of four twin prime pairs satisfies `32 <= n /\ 4 | n` (so `0, 4, 8, 12, 16, 20, 24, 28` all belong to `OEIS A399724`).
3. **`mod12_four_iff_binary`:** For all `n : Nat` with `n % 12 = 4`, `IsSum4Twin n <-> exists p1 p2, IsTwinPrime p1 /\ IsTwinPrime p2 /\ 5 <= p1 /\ 5 <= p2 /\ n = 16 + twinVal p1 + twinVal p2`.
4. **`a399724_finite_implies_infinitely_many_twin_primes`:** If `OEIS A399724` is finite (`exists N, forall n >= N, 4 | n -> IsSum4Twin n`), then there are infinitely many twin primes (`forall B, exists p > B, IsTwinPrime p`).
5. **`small_sum4_witnesses`:** Concrete witnesses for `32, 36, 40, 44, 48`.

## Honest scope

- **Proved:** Complete mod-12 reduction for twin prime contributions, exact binary twin-prime Goldbach reduction on `n % 12 = 4`, and unconditional implication (`A399724` finite -> infinitely many twin primes).
- **Open:** Finiteness of `OEIS A399724` itself remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA399724.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms` on all `10/10` exported theorems/helpers: strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
