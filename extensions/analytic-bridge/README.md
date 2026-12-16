# Analytic extension using an external source checkout

The optional bridge in this directory imports only the two Hecke input modules and their dependencies needed for the all-field functional equations. The upstream source files remain in your checkout.

## Statements

[Detected.lean](Detected.lean) is the current endpoint.
`SarnakK.Hecke.both_of_two_estimates` deduces both manuscript
statements from `InverseModels` and `Hypothesis K → Kai.OneBox K`.
The one-parameter theorem, graph detection, comparison windows
and the two functional equations are proved in the imported modules.
The manuscript's zero-free assumption is retained. The axiom audit
verifies these implications with both arithmetic inputs in scope.

[AllFields.lean](AllFields.lean) proves the completed Dedekind equation from the pinned FLT proof. [NonNorm.lean](NonNorm.lean) identifies the Hecke coefficients, archimedean parameters and local conductor depths. It proves the completed Hecke equation and the conductor estimate for arbitrary number fields. The proof uses neither a Rademacher bound nor the upstream seven-eighths theorem.

* `SarnakK.Hecke.both_of_arithmetic_sources` proves `Theorem12 K ∧ Theorem11 K` from `FilteredInverse`, `Kai.Simultaneous (integralCoordinates K)` and `∀ e s, MalcevCentralEstimate e s`. The conclusions are implications with the Hecke hypothesis.
* `SarnakK.Hecke.chowla_sarnak_of_arithmetic_sources` adds `ZeroFreeGerms K` to these premises and derives ordinary Chowla and uniform Sarnak for all coordinate systems.
* `SarnakK.Hecke.zeroFree_iff_hypothesis` identifies pure nonvanishing of the analytic germs with the project's bundled Hecke hypothesis.

[Arithmetic.lean](Arithmetic.lean) gives an alternative reduction. In
`both_of_three_estimates` the remaining assumptions are a family of
inverse models, a Cramér prime estimate in one integral basis under the
Hecke hypothesis and central factorization for noncommutative groups of
square orders starting at four. The variant `both_of_one_basis` takes
one-dimensional horizontal estimates in the basis used for the prime
estimate. The two functional equations are proved in this package.
Neither reduction establishes all three arithmetic inputs.

## Reproduction

Use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` from the parent project. In the parent project's `lean` directory run

```sh
lake build SarnakK.AnalyticKPackage SarnakK.AnalyticKSource SarnakK.AnalyticKUnconditional SarnakK.TowerInternal SarnakK.TowerKDetected
```

Obtain a local checkout of [Rogerhu12/hecke-seven-eighths at c77efa9237c4635ed61933fbca98722c359c984a](https://github.com/Rogerhu12/hecke-seven-eighths/tree/c77efa9237c4635ed61933fbca98722c359c984a). Preserve original Git blob bytes, including line endings. In Windows Git use `core.autocrlf=false` when checking out the revision. In this directory run PowerShell 7.

```powershell
./check.ps1 -Project /path/to/sarnak/lean -Source /path/to/hecke-seven-eighths
```

The script accepts `-Packages` for a precompiled Lake package cache and `-Lean` for an explicit executable. It performs no network requests and writes only under `.build/`. Use `-VerifyOnly` to validate the source tree, `-Workers 1` to reduce peak memory, and `-Reuse` to resume the same build after interruption. Use a fresh run after changing dependencies. The script rejects any named declaration in [Audit.lean](Audit.lean) with an axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

## Provenance and compatibility

The two source roots are [ExplicitHeckeFunctionalEquation.lean](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/HeckeSkeleton/ExplicitHeckeFunctionalEquation.lean) and [ChallengeCoefficients.lean](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/HeckeGeneral/Bridge/ChallengeCoefficients.lean). The script verifies the blob IDs of the 357 modules listed in [sources.json](sources.json), the upstream Apache 2.0 license, and `vendor/flt/{LICENSE,NOTICE,ATTRIBUTION.md}`.

The upstream release targets Lean 4.35.0-rc3. For Lean 4.35.0 the script raises the typeclass search budget in `FLTReuse.M9685560aae711685`. In three build-only copies of `FLTReuse.Mbbd20d45a2a367d5`, `FLTReuse.M30522dff17530fac` and `FLTReuse.M5f45d95373ba8300`, it replaces a single field projection by the explicitly qualified `MeasureTheory.QuasiMeasurePreserving.mono_left h1`. Statements are unchanged. The generated copies carry modification notices. The source checkout is never modified.
