# Optional analytic proofs for Sarnak over K

These two extensions use a compiled checkout of the Sarnak Lean project. Their source trees, build scripts, original third-party notices and axiom reports are included. No compiled artifacts are required from the upstream Hecke repository.

Use the **non-norm** extension for the full analytic bridge. It compiles the relevant part of the **all-fields** extension from source automatically. Keep the two directories side by side.

| Extension | Verified endpoint | Other premises |
| --- | --- | --- |
| [all-fields](all-fields/README.md) | The completed Dedekind zeta equation for every number field | None for the Dedekind equation |
| [non-norm](non-norm/README.md) | The completed Hecke equation for every unitary character, and the conductor estimate | None for the functional equations or the conductor estimate |
| [non-norm](non-norm/NonNorm.lean) | `SarnakK.Hecke.chowla_sarnak_of_arithmetic_sources` | The filtered inverse theorem, the simultaneous prime estimate, the Mal'cev central estimate, and nonvanishing of the Hecke germs |

The scripts were checked with Lean 4.35.0 on Windows and PowerShell 7. The parent project uses Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The vendored source revision, compiler adjustments, and exact build commands are documented in the two extension READMEs. The non-norm build verified 357 upstream module blobs. Three of those modules use a build-time name qualification for a Mathlib API change. One needs a larger typeclass search budget.

The verification transcripts are [all-fields/verification.log](all-fields/verification.log) and [non-norm/verification.log](non-norm/verification.log). The scripts reject unexpected axioms. Both reports passed with only `propext`, `Classical.choice`, and `Quot.sound`. The Hecke zero-free theorem itself is outside this source graph.
