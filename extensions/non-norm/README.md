# Hecke functional equations over arbitrary number fields

This standalone extension attaches the pinned non-norm Hecke equation to the all-fields Dedekind extension. It uses the locally compiled parent project and imports exactly the source graph of two Hecke modules. The upstream challenge solution and its zero-free theorem are outside that graph.

## Main theorems

* `SarnakK.Hecke.both_of_arithmetic_sources` applies the project's internal window construction. Its three remaining premises are `FilteredInverse`, `Kai.Simultaneous (integralCoordinates K)` and the family of `MalcevCentralEstimate e s` statements. It derives the two implications `Theorem12 K ∧ Theorem11 K`.
* `SarnakK.Hecke.chowla_sarnak_of_arithmetic_sources` adds `ZeroFreeGerms K` to those three premises and derives ordinary Chowla and uniform Sarnak for every coordinate system.

Both proofs supply the functional equations internally.

## Reproduce

Use Lean 4.35.0 and the parent project's locked Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. In the parent project's `lean` directory, compile the local prerequisites.

```sh
lake build SarnakK.AnalyticKPackage SarnakK.AnalyticKSource SarnakK.AnalyticKUnconditional SarnakK.TowerComparisonConclusion SarnakK.TowerInternal
```

Place the optional `all-fields` directory alongside this directory. From this directory, run PowerShell 7.

```powershell
./check.ps1 -Project /path/to/sarnak/lean
```

The default project path is `../../lean`. The script accepts `-AllFields`, `-Packages` and `-Lean` for alternative paths to the all-fields source, compiled Lake packages and compiler. It never fetches files. Point `-Source` to a clean checkout of the upstream commit if using that checkout instead of the default `upstream` directory. Use `-Workers 1` to limit peak memory. At most two modules run in parallel, each using two Lean threads by default. A fresh run rechecks every selected file. `-Reuse` skips modules checked in the same build directory with unchanged source and compiler version. Use a fresh run after changing Mathlib or local dependency caches. `-VerifyOnly` checks the source digests. `-ModulesOnly` stops after compiling the upstream modules. With that flag, `-Through N` selects just the first N import levels.

The generated files and logs are in `.build/`. The audit checks the named declarations against the allowlist of `propext`, `Classical.choice` and `Quot.sound`.

## Source provenance

The source graph is pinned at [Rogerhu12/hecke-seven-eighths, commit c77efa9237c4635ed61933fbca98722c359c984a](https://github.com/Rogerhu12/hecke-seven-eighths/tree/c77efa9237c4635ed61933fbca98722c359c984a). The roots are [ExplicitHeckeFunctionalEquation.lean](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/HeckeSkeleton/ExplicitHeckeFunctionalEquation.lean) and [ChallengeCoefficients.lean](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/HeckeGeneral/Bridge/ChallengeCoefficients.lean). [sources.json](sources.json) lists the original paths, blob IDs and dependencies in topological order. There are 317 FLTReuse modules, 38 HeckeGeneral modules and 2 HeckeSkeleton modules. Each Git blob ID is verified before compilation. Lean 4.35.0 requires a larger typeclass search budget for the finite-place measure in `FLTReuse.M9685560aae711685`. The script sets `synthInstance.maxHeartbeats` to 800000 and `maxHeartbeats` to 3200000 for that module. The upstream file is unchanged.

Mathlib moved `QuasiMeasurePreserving` to the `MeasureTheory` namespace. In build-only copies of `FLTReuse.Mbbd20d45a2a367d5`, `FLTReuse.M30522dff17530fac` and `FLTReuse.M5f45d95373ba8300`, the script replaces one use of `h1.mono_left` with the explicit application `MeasureTheory.QuasiMeasurePreserving.mono_left h1`. No statement changes. Each generated copy carries a modification notice in `.build/compat`. The pinned source bytes stay intact. The vendored source tree retains the original [project license](upstream/LICENSE) and the FLT [LICENSE](upstream/vendor/flt/LICENSE), [NOTICE](upstream/vendor/flt/NOTICE) and [ATTRIBUTION.md](upstream/vendor/flt/ATTRIBUTION.md). The licenses are Apache 2.0. The upstream FLT notice credits Anthropic, PBC, 2026.

## Mathematical interface

The local computations match relative conductor depth zero and positive depth, canonical archimedean behavior, normalized ideal coefficients, and the sign in the logarithmic norm twist. The source functional equation and bound on the completed function imply the uncompleted identity and its quadratic growth by `SarnakK.AnalyticKSource`. The separate Dedekind proof handles the norm twists, including the trivial character, for every signature. `unconditional_conductor` bounds any project regularization, and `unconditional_disk_growth` gives the resulting disk bounds and the pole alternative. The comparison corollaries retain the filtered inverse, prime, central and comparison-window assumptions, and the uniform statement takes `ZeroFreeGerms K`.
