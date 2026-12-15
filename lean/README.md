# Sarnak over a number field in Lean

This directory formalizes the implication **ordinary Chowla ⇒ uniform Sarnak**
in [the manuscript](../Sarnak_Number_Fields_AMS.pdf) for every number field.
The arithmetic proof from the Hecke hypothesis remains open in this code.
The project extends the block argument of
[Norm90732 with Codex](https://github.com/Norm90732/sarnak-lean).

## What the kernel checks

The entry point is [Field.lean](SarnakK/Field.lean). The following names live
in the `SarnakK` namespace.

| Name | Logical status |
| --- | --- |
| `Theorem11 K` | Proposition stating the conditional dynamical theorem |
| `Theorem12 K` | Proposition stating the conditional affine theorem |
| `theorem11_of_theorem12` | Proof of the implication for each field |
| `chowla_implies_sarnak` | Proof of the implication in fixed coordinates, independent of the Hecke hypothesis |
| `sarnak_of_affine` | Proof for a single region, with the affine conclusion on that region as hypothesis |
| `sarnak_of_even` | Proof for a single region and one weight, assuming only its even shift correlations |
| `disjoint_of_even` | Proof for bounded real weights on an additive group and general sampling windows |

The number field has degree $D=[K:\mathbb Q]$. Integral coordinates identify
$\mathcal O_K$ with $\mathbb Z^D$. The windows are sampled at **real**
$R\to+\infty$. Their membership test for $R>0$ is
$e(n)/R\in\Omega$. The boundary must have zero Lebesgue measure.
Neither positive volume nor measurability of the set itself is assumed.
The two arithmetic functions are defined by the prime factors, with
multiplicity, of the ideal $(n)$. Both vanish at zero.

The dynamical conclusion is

$$
\lim_{R\to\infty}\sup_{x\in X}
\left|\frac{1}{R^D}\sum_{e(n)/R\in\Omega} w(n) f(T^n x)\right|=0.
$$

Here $X$ is compact metric and $f$ is continuous and complex valued.
`ZeroEntropy` uses the spanning-set definition along the full half-open
cubes. For every distance tolerance and every $d>0$, sufficiently large
cubes have spanning sets of size at most $\exp(d H^D)$. This is a direct
definition for the additive action. No equivalence with a separate entropy
API is claimed.

## Proof map

1. [Arithmetic](SarnakK/Arithmetic.lean) specializes the mixed affine
   assertion to distinct translates of one weight, with unit slopes and
   constant multiplier. Apply this once for each weight. This avoids a
   separate squarefree approximation in the **dynamical** step.
2. [Products](SarnakK/Products.lean) expands two products with opposite
   signs. All odd moments cancel. Subtracting the empty term before the
   limit handles null regions without dividing by a lattice-point count.
3. [Geometry](SarnakK/Geometry.lean) packs disjoint sup-norm balls around
   scaled lattice points. A lost point under translation lies close to the
   frontier. The volume of its shrinking neighbourhood tends to zero.
4. [Dynamics](SarnakK/Dynamics.lean) fixes a cube and an orbit net, applies
   concentration simultaneously to the finitely many words, then introduces
   the starting point. [Complex](SarnakK/Complex.lean) rescales the real and
   imaginary parts. [Disjointness](SarnakK/Disjointness.lean) combines them.
5. [Local](SarnakK/Local.lean) defines the local Gowers expression using an
   origin and its adjacent vertices, retaining all cubes inside the box,
   including degenerate ones. [Diagonal](SarnakK/Diagonal.lean) passes from
   convergence on all subpower sequences to a uniform power threshold and
   the iterated limit.

## Number-field arithmetic

[ArithmeticMain](SarnakK/ArithmeticMain.lean) gives the statements connecting
the arithmetic modules. The proof of `ordinary_iff_even` in
[Core](SarnakK/Core.lean) is independent of the Hecke hypothesis. For a
fixed integral coordinate system the following assertions are equivalent.

* Ordinary cancellation for all nonempty families of pairwise
  nonproportional affine forms, arbitrary periodic complex multipliers,
  and a separate choice of Möbius or Liouville at each form.
* Vanishing of the **unweighted even** Liouville correlations on distinct
  integral shifts in each bounded Jordan region.

The equivalence also holds on a single fixed region. For a family of
$k$ shifts, [PeriodicShifts](SarnakK/PeriodicShifts.lean) uses arbitrarily
many disjoint copies translated by multiples of a period. Cross terms use
$2k$ distinct shifts. [Unweight](SarnakK/Unweight.lean) then applies
Cauchy–Schwarz and translation invariance of the limiting average. This
explains the all-orders quantifier.

For a *fixed* order $r$, [Transfer](SarnakK/Transfer.lean) proves
`recovery_iff_shift`. Keeping the periodic multiplier preserves the bound
$k\le r+1$. The following steps give the reduction.

1. [Dilation](SarnakK/Dilation.lean) clears the denominators of all shifts
   by a common positive integer and tracks the periodic slice at the
   rescaled real cutoff.
2. [Sieve](SarnakK/Sieve.lean) and [Mixed](SarnakK/Mixed.lean) replace
   each Möbius entry by a finite periodic square sieve times Liouville.
   [Packing](SarnakK/Packing.lean) bounds the number of nonzero hits of
   $an+b$ in an ideal $I$ by $O(R^D/\mathrm N I)$. A hit and differences
   of distinct hits both have norm at least $\mathrm N I$.
   [Tail](SarnakK/Tail.lean) sums over ideal squares by dyadic ideal
   counting. The estimates include nonprincipal ideals and impose no
   coprimality condition on the slope.
3. [AnnulusTail](SarnakK/AnnulusTail.lean) controls the omitted thin
   regions near archimedean coordinate hyperplanes by disjoint translates.
   [Cutoff](SarnakK/Cutoff.lean) proves the exact harmonic weight conversion
   and `recovery_of_sliced`.

### Short boxes

[BoxPositive](SarnakK/BoxPositive.lean) partitions the cube sum into
squares of parallel face sums. [Moment](SarnakK/Moment.lean) removes the
root in the decay assertion. [CubeCount](SarnakK/CubeCount.lean) and
[Distinct](SarnakK/Distinct.lean) show that the degenerate cubes have
vanishing relative density. The denominator still counts all cubes.
The theorem `shortBoxTarget_iff_distinct` keeps the joint condition
$h\to\infty$, $X\to\infty$, $\log h/\log X\to0$.

[Converse](SarnakK/Converse.lean) proves the **reverse** implication from
ordinary even Liouville correlations to iterated local uniformity. The
nonnegative cube sum allows enlargement to the Jordan box constructed
in [OuterBox](SarnakK/OuterBox.lean). At fixed $h$ there are finitely many
correlations, then the proof sends $h$ to infinity. This does not give the
joint short-box estimate.

[ShortTransfer](SarnakK/ShortTransfer.lean) and [Net](SarnakK/Net.lean)
reduce the analytic problem to inverse detection and maximal cancellation
for fixed test classes. They include finite nets for equicontinuous
families of observables. [PrimeTransfer](SarnakK/PrimeTransfer.lean)
proves the harmonic lowering identity for ordered products of prime
elements. [Amplification](SarnakK/Amplification.lean) gives the finite
iteration contradiction *assuming* its stated step and endpoint estimates.

### Recovery and prime replacement

[Erase](SarnakK/Erase.lean) proves a finite exponential bound for the choice
of a word from a fixed dictionary after observing independent uniform
residues. Its limit theorem assumes centered real rows bounded by one and
subexponential dictionary size in the number of primes.
[PairForms](SarnakK/PairForms.lean)
proves that distinct slopes have invertible differences for every
sufficiently large rational prime. The residue ring may have zero divisors.

[VonNeumann](SarnakK/VonNeumann.lean) proves the generalized von Neumann
inequality by repeated Cauchy–Schwarz on finite additive groups.
`gowersPower n f` denotes $\|f\|_{U^{n+1}}^{2^{n+1}}$.
[Residue](SarnakK/Residue.lean) and [Twist](SarnakK/Twist.lean) apply it
first to the prime variable, then to a distinguished shift after absorbing
a character. [Embedding](SarnakK/Embedding.lean),
[CubeExpansion](SarnakK/CubeExpansion.lean) and
[BoxEmbedding](SarnakK/BoxEmbedding.lean) lift supported cubes through
maps preserving differences. [LatticeMean](SarnakK/LatticeMean.lean)
identifies the double sum with the normalized residue mean.

For $k\ge2$ and $r\ge\max(2,k-1)$, the finite estimate in
[Replacement](SarnakK/Replacement.lean) and
[BoxReplacement](SarnakK/BoxReplacement.lean) has the form

$$
|\mathrm{mean}|\le
\|g\|_{U^k(A)}+
\mathbb E_y\left|M(y)-\sum_l c_l\chi_l(y)\right|+
\left(\sum_l|c_l|\right)\|f\|_{U^r(B)}.
$$

Here $g$ is the vertical discrepancy and $f$ the distinguished word,
before the allowed phase twists. The single-word inequality is
`box_twisted_sum`, with the ambient group size as denominator. These are
quantitative inequalities for arbitrary admissible data. The right side
still needs analytic estimates.

### The one-form case and the remaining shift orders

[SingleRecovery](SarnakK/SingleRecovery.lean) proves
`single_affine_of_local` from the iterated local limit at **one** order
$r\ge 2$. It allows any nonzero slope, either sign weight, a periodic
complex multiplier and any finite list of extra squarefree indicators.
The proof slides by $Q_h-d$ for the shift $d$, so the local word has
base point $n$ throughout.
[PeriodicFourier](SarnakK/PeriodicFourier.lean) uses every residue class.
[CubePhase](SarnakK/CubePhase.lean) embeds in the group of modulus $2h$,
giving a factor $2^D$.
[LocalLimit](SarnakK/LocalLimit.lean) proves eventual bounds for each
fixed annulus before using its real limsup.

[ExtraSquares](SarnakK/ExtraSquares.lean) proves that insertion of
squarefree indicators preserves any bounded cancellation statement
against all periodic multipliers. Keeping $(2)$ in a cofinal family of
sieves kills zeros exactly. The extra forms may coincide with any other
form and do not count against the order budget. For multiple signed
forms `recovery_with_extra_squares` takes `RecoveryTarget K` as input.

### Additional estimates for the manuscript argument

The following results verify individual steps. Their hypotheses still
have to be established for the constructions in the manuscript.

| Module | Result and scope |
| --- | --- |
| [LiftCRT](SarnakK/LiftCRT.lean) | A common correction for compatible lattice congruences, via integer matrices and adjugates. |
| [TwoLabels](SarnakK/TwoLabels.lean) | A bounded integral polynomial on a sufficiently large congruence grid is constant. Coprime denominator powers then give integral descent under the specified substitutions. |
| [LocalFactor](SarnakK/LocalFactor.lean) | Pairwise uniformity of cube vertices and an explicit bound $2^k k^2 D^2 / p^2$ for the deviation of the local factor at $p\ge 2D$, including ramified primes. This supplies the local estimate only. |
| [GramSelection](SarnakK/GramSelection.lean) | A simultaneous choice for four families from diagonal and off-diagonal bounds on a weighted Gram matrix. |
| [Hellinger](SarnakK/Hellinger.lean) | A weighted total variation estimate from mutual information on finite alphabets. |
| [Sampling](SarnakK/Sampling.lean) | Exact inclusion covariance, overlap counts and one sample with simultaneous size and weighted error bounds. |
| [RecordFit](SarnakK/RecordFit.lean) | Transfer of fitting error, a common observation from uniform bias bounds, and the loss in removing a prefix. |
| [ComplexErase](SarnakK/ComplexErase.lean) | Complex test words, growing row bounds and adaptive selection. The row estimate uses the unmarked and marked site masses. |
| [BoundedDifferences](SarnakK/BoundedDifferences.lean) | Uniform concentration for records selected after drawing the independent residues. Combines [resampling](SarnakK/Resample.lean), a [two-sided exponential bound](SarnakK/FiniteMax.lean) and [extension from a common good set](SarnakK/RecordExtension.lean). |

### From local factors to the prime model

[KaiForms](SarnakK/KaiForms.lean) checks the finite-index condition for
scaled cube vertices and the use of two separate copies for a single
form. [EulerTail](SarnakK/EulerTail.lean) gives convergence of the
Euler product with a uniform tail error of order $1/w$ at fixed order.
[PrimeModel](SarnakK/PrimeModel.lean) defines the principal von Mangoldt
weight and the normalized small-prime model. Under the explicit
mixed-moment formula `PrimeMixedInput`, it proves `primeModel_iterated_limit`
by expanding the product over cube vertices. Establishing the mixed-moment
formula for the actual prime boxes still requires the linear forms theorem
and the lattice count. [PrimeClasses](SarnakK/PrimeClasses.lean) reduces
that input to counts of products of von Mangoldt weights in fixed residue
classes. [ProductAverage](SarnakK/ProductAverage.lean) separates the local
averages over the small primes.

### From independent marks to a common observation

[CommonObservation](SarnakK/CommonObservation.lean) uses
[MarkAverage](SarnakK/MarkAverage.lean), [PairLipschitz](SarnakK/PairLipschitz.lean)
and [RowTail](SarnakK/RowTail.lean). Its theorem `RecordFit.common_observation`
starts with one- and two-row mass bounds and fits that agree at hits. It
controls the common observation even when the record is selected from the
entire residue vector. To apply it one still needs the arithmetic construction
of the records, the row bounds, the estimates for the fitted rows and the
asymptotic parameter choices. [ResidueObservation](SarnakK/ResidueObservation.lean)
specializes the bound to divisibility indicators with a row-length bound
and at most one common site per pair of rows.
[ObservationBudget](SarnakK/ObservationBudget.lean) eliminates the
exponential-moment parameter. With $M$ independent residues, $J$ possible
records, $\log(2J)\le M\varepsilon^2$ and $0<\varepsilon\le 1/2$, the bound is

$$
F_{\rm common}\le 4F_2+2F_1+384C\varepsilon+
2(4Mb+16C)M\exp(-C/b).
$$

Here $C$ bounds the weighted mass of one row, $Mb$ bounds the mass
of each distinct pair, and $F_1,F_2$ are the two fitted-row errors.

## Open obligations

`recovery_iff_multi_shift` reduces fixed-order recovery to periodic
Liouville shifts with $2\le k\le r+1$. The entry point
`both_of_short_and_multi` takes `ShortBoxTarget K` and
`MultiShiftRecovery K` as explicit hypotheses.

The direct route in `both_of_distinct_and_sliced` has two explicit
arguments. Neither is declared as an axiom.

| Input | Missing mathematical work |
| --- | --- |
| `ShortBoxTarget K`, equivalently its distinct-cube version | Derive joint decay from the Hecke hypothesis. In the manuscript route this requires the inverse theorem, arithmetic cancellation against the resulting polynomial orbits, and the rigidity, scale and approximation estimates for the iteration. |
| `SlicedRecovery K`, sufficient for `RecoveryTarget K` | From the order-$r$ local limit obtain the ordinary harmonic slice cancellation for distinct Liouville shifts with a periodic multiplier. Construction of the exterior predictors and small dictionaries, their weighted estimates, the prime-model uniformity theorem and the limiting approximations remain open. |

The all-orders route `both_of_even_recovery` can use the weaker
`EvenRecovery K` instead. The forward implication from local uniformity
to even shift cancellation also remains open. A successful build checks
the reductions with their stated hypotheses. It does not prove Theorems
1.1 and 1.2 from the Hecke hypothesis alone.

[Hecke](SarnakK/Hecke.lean) specifies the analytic input via the idèle
class group, local values, the ideal Dirichlet series, continuation and
nonvanishing. The external Hecke proof is not imported.

## Reproduction

With elan, Git and Python 3 available, run from this directory

```sh
lake exe cache get
lake build
python3 audit.py
```

Lean is pinned to 4.35.0. Mathlib is pinned to
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The audit runs Lean on
[Audit.lean](Audit.lean) and fails if any selected declaration uses an axiom
outside `propext`, `Classical.choice` and `Quot.sound`. The theorem types
must still be read to see their mathematical hypotheses.

## Sources and changes

* [Norm90732/sarnak-lean at 50f62eae](https://github.com/Norm90732/sarnak-lean/tree/50f62eae6f99e85ae5559a69323e3c0a991c9a47/proof),
  Apache-2.0. The finite-product estimates, sliding and covering proofs
  adapt `SarnakBlocks.lean`. The affine specialization follows
  `FromAffine.lean`. The complex step credits
  [@58trgrgy2s-oss](https://github.com/lefttosolve2/open-math-agents/blob/488a1f5038b958de7e978b77c1df4cbd9fbff24b/proofs/wp-sarnak-conjecture.R1.H1.lean).
  See [LTS-NOTICE](LTS-NOTICE). The one-dimensional arithmetic libraries
  are not used as a proof over number fields.
* [Rogerhu12/hecke-seven-eighths at c77efa92](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/Challenge/HeckeSevenEighthsChallenge.lean),
  Apache-2.0. The challenge statement is adapted as a proposition for
  a single field.
* [Vlado-V/ordinary-chowla](https://github.com/Vlado-V/ordinary-chowla)
  and its [proof guide](https://github.com/Vlado-V/ordinary-chowla/blob/HEAD/PROOF.md)
  inform the decomposition into ordinary recovery, dictionary estimates,
  and progression detection. The number-field reductions here follow
  the manuscript in this repository. No integer theorem is invoked over
  a general ring of integers.
* This Lean extension was developed with Codex. The [Apache-2.0 license](LICENSE)
  in this directory covers the code here.
