# All-signature Dedekind zeta extension

This optional extension supplies the classical Dedekind equation for **every number field** in the universe of the Sarnak project. It compiles independently of the parent project's default target and writes only to `.build/` in this directory.

## Results

* `SarnakK.Hecke.dedekindEquation` proves `DedekindEquation K`. The proof uses the entire pole-cleared function in the vendored package. The local adapter proves reflection at the two endpoints by analytic continuation and deduces the required global growth bound from the logarithmic order estimate.
* `SarnakK.Hecke.NonNormEquation.all_completed` obtains `CompletedHecke K` from `NonNormEquation K`. It requires no further hypothesis about the norm twists or their conductor.
* `SarnakK.Hecke.both_of_comparisons_nonNorm` and `SarnakK.Hecke.uniform_of_comparisons_nonNorm` specialize the project's comparison theorems. The hypotheses for filtered inverse theory, the prime estimate, the central estimate, comparison windows and the non-norm functional equation remain. The uniform corollary also takes `ZeroFreeGerms K`.

## Reproduce

Use Lean 4.35.0 and the parent project's locked Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. In the parent project's `lean` directory, compile the two imports.

```sh
lake build SarnakK.AnalyticKPackage SarnakK.TowerComparisonConclusion
```

From this extension's directory, run PowerShell 7 against the compiled project.

```powershell
./check.ps1 -Project /path/to/sarnak/lean
```

The default project path is `../../lean`. If the compiled dependencies are in another existing package cache, pass `-Packages /path/to/.lake/packages`. Use `-Lean /path/to/lean` to select the compiler executable and `-Jobs 2` to specify its thread count. The script performs no downloads. It checks the six upstream file digests, rebuilds the three upstream modules, compiles `AllFields.lean`, and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound` in the five reports from `Audit.lean`. Inspect `.build/Audit.log` for the individual reports. The upstream proof emits linter and deprecation warnings with this compiler. The logs stay in `.build/`.

## Provenance

The six files under [vendor/flt](vendor/flt) are unchanged copies of [Rogerhu12/hecke-seven-eighths, commit c77efa9237c4635ed61933fbca98722c359c984a](https://github.com/Rogerhu12/hecke-seven-eighths/tree/c77efa9237c4635ed61933fbca98722c359c984a/vendor/flt). The original [LICENSE](vendor/flt/LICENSE), [NOTICE](vendor/flt/NOTICE) and [ATTRIBUTION.md](vendor/flt/ATTRIBUTION.md) accompany the three Lean files. The upstream NOTICE identifies Fermat's Last Theorem in Lean 4, copyright 2026 Anthropic, PBC, released under Apache License 2.0.

| Upstream module | Git blob | Role |
| --- | --- | --- |
| `FLTReuse.M1868db956c866c8d` | `842ce8a91e6431279bb17d91b69c4319a1d5d0f3` | Lean elaboration support |
| `FLTReuse.M84a19a4b46484342` | `c1168fbaf85f39b11c3d6d649da8e844d5440425` | Proof of the completed Dedekind zeta package |
| `FLTReuse.Mb863247be1ef9c3e` | `d5daa7308d4c96a580be56cf8d71aac3067697be` | Export of `NumberField.exists_completedDedekindZeta_package` |

The upstream checkout targets Lean 4.35.0-rc3. Here the three modules are compiled from source against the same Lean and Mathlib as the Sarnak project. The upstream Hecke zero-free theorem is outside this import graph.
