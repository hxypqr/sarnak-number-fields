# Sarnak over a number field in Lean

[Theorem statements](#what-the-kernel-checks) · [Proof map](#proof-map) · [Build and audit](#reproduction) · [Analytic extension](../extensions/README.md) · [Manuscript](../Sarnak_Number_Fields_AMS.pdf)

## Current proof status

The library proves the implication from ordinary affine Chowla to uniform
Sarnak for every number field. It also derives **both manuscript theorems
under explicit additional assumptions**. The graph and window comparison
is proved in [`comparison_windows`](SarnakK/TowerInternal.lean) from a central
factorization estimate. A proof using only [the Hecke hypothesis](SarnakK/Hecke.lean)
remains open.

### Two routes to the joint conclusion

Both routes yield `Theorem12 K ∧ Theorem11 K`. Each conjunct has the
Hecke hypothesis as an antecedent. All theorem names below belong to
the `SarnakK.Hecke` namespace.

1. [`both_of_sources`](SarnakK/TowerInternal.lean) uses the five
   [inputs listed below](#both-manuscript-conclusions). The companion
   `chowla_sarnak_of_sources` also takes [`ZeroFreeGerms K`](SarnakK/KaiKZeroFree.lean)
   and gives ordinary Chowla and uniform Sarnak in every integral coordinate
   system. The [analytic extension](../extensions/non-norm/NonNorm.lean)
   supplies both functional equations. Its `both_of_arithmetic_sources`
   retains the inverse theorem, simultaneous prime estimate and central
   factorization. The corresponding direct conclusion,
   `chowla_sarnak_of_arithmetic_sources`, also takes `ZeroFreeGerms K`.
2. [`both_of_models_lines`](SarnakK/TowerKModels.lean) uses
   `InverseModels` and the same two functional equations. It requires a
   proof that under the Hecke hypothesis some **single** choice of integral
   coordinates admits both [`Kai.CramerSaving`](SarnakK/MixedKKaiCorollary.lean)
   and [`Horizontal.LineEstimate`](SarnakK/DetectKLineTest.lean) at every
   order $s^2$ with $s\ge 2$. The conclusion still covers every choice of
   coordinates.

### How to check the hypotheses

After the [build](#reproduction), use the following commands in a Lean file
in this project. The two definitions show where the Hecke hypothesis
enters. The types of the proofs show which other inputs are required.

```lean
import SarnakK

#print SarnakK.Theorem11
#print SarnakK.Theorem12
#check SarnakK.chowla_implies_sarnak
#check SarnakK.Hecke.both_of_sources
#check SarnakK.Hecke.both_of_models_lines
#print axioms SarnakK.Hecke.both_of_sources
```

The [core audit at `404f840`](https://github.com/hxypqr/sarnak-number-fields/commit/404f84076f60fcb2671b1be4764717ca67528371) covers **11,539 named declarations**.
The [separate extension checks](../extensions/README.md) have their own
build scripts and audit reports. A joint local Lean check on 16 December
2026 covered **11,555 distinct declarations** across the three lists.

| List | Declarations checked |
| --- | ---: |
| [Core](Audit.lean) | 11,539 |
| [Dedekind](../extensions/all-fields/Audit.lean) | 5 |
| [Hecke](../extensions/non-norm/Audit.lean) | 12 |

The two extension lists share `NumberField.exists_completedDedekindZeta_package`.
The union adds 16 distinct names to the core list. The GitHub workflow
builds and audits the core. The extension scripts check the other two
lists separately. An axiom audit checks the dependencies of each proof
under its stated hypotheses.

### Guide to the intermediate reductions

The project extends the block argument of
[Norm90732 with Codex](https://github.com/Norm90732/sarnak-lean).
The sections below record successive reductions. Statements about
remaining inputs in those sections refer to the particular theorem
being discussed. The [joint conclusion](#both-manuscript-conclusions)
incorporates later proofs of intermediate steps.

The [porting guide](#porting-the-ordinary-chowla-argument) compares
the individual proof steps with the integer development. The
[`both_of_separated_and_windows`](SarnakK/WindowRecovery.lean) allows
auxiliary randomness in the ordinary law. A deterministic alternative
is [`both_of_fixed_and_records`](SarnakK/RecordRecovery.lean).
Earlier reductions express the problem in terms of short-box
cancellation and the construction of ordinary-law records.
[PrimeRecord](SarnakK/PrimeRecord.lean) specifies the data used for the
last step of the proof. The cancellation of their marked products is
proved inside Lean.

Three intermediate results are available separately.

* [The finite-level reduction](SarnakK/LevelRecovery.lean) makes the
  remaining assumptions on the prime supply, short boxes and rows explicit.
* [The exterior law](SarnakK/ConditionalWords.lean) gives the conditional
  probability of each finite sign word at arbitrary sites in the field.
* [The finite entropy step](SarnakK/EntropyStep.lean) gives one subset
  of messages and the recovery error bound for finite public data.

The [detailed notes](#the-exterior-lemma-on-a-bounded-jordan-window)
describe which parts of the dictionary and recovery argument these
results cover.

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
correlations, then the proof sends $h$ to infinity. The separate localization
argument below upgrades this conclusion to joint decay.

### Changing the length without a rate

The [mathematical proof](Localization.md) follows the Lean declarations,
including the support factor and the two ranges of lengths.

For a fixed coordinate system and order $s\ge 2$, let $U(h,X,L)$
denote the local average on the archimedean annulus, normalized by $X^D$.
The following three conditions are equivalent, with each condition required
for every $L>1$.

1. For each $\varepsilon>0$ there is **one** integer $h>0$ with
   $U(h,X,L)<\varepsilon$ for every sufficiently large real $X$.
2. The iterated local limit is zero.
3. $U(H,X,L)$ tends to zero as $H,X\to\infty$ independently.

The implication from 1 to 3 is [`FixedSide.joint`](SarnakK/JointLengths.lean).
The short-box statement restricted to subpower sequences fits between
3 and 2 by [Diagonal](SarnakK/Diagonal.lean). This leaves the first
condition as a sufficient analytic estimate. It still has to be proved
for the Liouville weight under the Hecke hypothesis.

The main deterministic estimate is [`localize_cube`](SarnakK/Localization.lean).
There is a constant $C$ such that, for each fixed $h$ and tolerance $\eta>0$,
all sufficiently large $H$ and all real one-bounded $f$ satisfy

$$
\|f\|_{U^s(Q_H)}^{2^s}
\le C\,\mathbb E_{t\in Q_H}\|f(t+\cdot)\|_{U^s(Q_h)}+\eta.
$$

The proof keeps the increments of the large cube in the ring modulo
$2H$. It slides the origin over the small box and groups the other
vertices by a direction each contains. In [SparseVN](SarnakK/SparseVN.lean)
the Cauchy–Schwarz bound gains a factor
$(|D_0|/|G|)^{2^s-s-1}$, where $D_0$ contains the differences of support
points of the distinguished function on $G$. This cancels the excess
powers of the large modulus in [LocalDual](SarnakK/LocalDual.lean).
For $H\le X$ the translated starts fit in a bounded region at scale $X$.
For $H\ge X$ the same argument at scale $H$ works separately for every
start in the annulus. See [MovingCover](SarnakK/MovingCover.lean).
The implication from ordinary Chowla to unrestricted joint decay
is [`joint_of_ordinary`](SarnakK/JointLengths.lean).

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

### A shorter last step when all orders are available

For $k$ distinct shifts we use word order $s\ge k$ and distinguish a
shift at zero. Put $T(p)=\mathbb E_x\prod_j w_j(x+a_jp)$ on the finite
residue ring. Write $P$ for a nonnegative majorant, $M$ for the model
at a fixed sieve level and $b$ for any complex coefficient with
$|b|\le P$. [PrimeMajorant](SarnakK/PrimeMajorant.lean) proves

$$
|\mathbb E_p b(p)T(p)|^2
\le (\mathbb E P)
\left(\|P-M\|_{U^k(A)}+C\|f\|_{U^s(B)}\right).
$$

Here the first norm uses the lattice discrepancy before zero extension,
the zero-slope word is the zero extension of a linear phase times $f$,
and $|M|\le C$. The proof has three steps.

1. Cauchy–Schwarz removes the amplitude of $b$ and gives the second
   moment against $P$. [SecondVertical](SarnakK/SecondVertical.lean)
   fixes the difference of the two horizontal starts. Each pair of words
   then has a common slope, so order $k$ suffices to replace $P$ by $M$.
2. Regard $M\overline{T}$ as one bounded vertical factor.
   [BoundedVertical](SarnakK/BoundedVertical.lean) eliminates it along
   with the other $k-1$ slopes. This extra direction explains $s\ge k$.
   The argument needs no smoothness or Fourier expansion of $b$ or $M$.
3. [LatticeLift](SarnakK/LatticeLift.lean) chooses the rational prime
   modulus and constructs the words. [LatticeMajorant](SarnakK/LatticeMajorant.lean)
   restores the lattice normalization. [PrimeMass](SarnakK/PrimeMass.lean)
   bounds the mass using one fixed cutoff. [PrimeWordLimit](SarnakK/PrimeWordLimit.lean)
   first selects the sieve level, then sends the scale to infinity.
   [PrimeOnly](SarnakK/PrimeOnly.lean) sets $b$ to zero off the selected
   prime elements, so proper powers contribute exactly zero.

The original, lower-order route remains available through
[PhasedDiscrepancy](SarnakK/PhasedDiscrepancy.lean) and
[BoxReplacement](SarnakK/BoxReplacement.lean). The all-orders argument
does not improve the fixed-order range $k=s+1$.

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
and a lattice count. [PrimeClasses](SarnakK/PrimeClasses.lean) reduces
that input to counts of products of von Mangoldt weights in fixed residue
classes. [ProductAverage](SarnakK/ProductAverage.lean) separates the local
averages over the small primes.

[ClassCRT](SarnakK/ClassCRT.lean) lifts the simultaneous residues to
integral base and increment coordinates. It reindexes the sum on the
corresponding affine lattice and factors the Euler product, including
the primes dividing the modulus. On growing translated integral cubes
[EmptyClass](SarnakK/EmptyClass.lean) proves the unweighted lattice count.
[PairClass](SarnakK/PairClass.lean) obtains the one-vertex count from
the product domain of two independent copies by positivity. Thus
`PrimeClasses.prime_translated_cubes_of_twoForms` requires counts involving
at least two forms, including that product domain. The asymptotic for
these weighted counts remains an input.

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

### Applying the observation estimate over the ring of integers

* [IdealLaw](SarnakK/IdealLaw.lean) proves the conditional CRT identity.
  [WindowLaw](SarnakK/WindowLaw.lean) transfers it to ordinary windows
  for fixed moduli. [Transversal](SarnakK/Transversal.lean) proves that
  the half-open coordinate cube represents every residue modulo its side
  once. [MarkCorrelation](SarnakK/MarkCorrelation.lean) treats arbitrary
  nonzero ideals, including overlapping prime factors and shifted marks.
* [IdealRows](SarnakK/IdealRows.lean) gives the row count
  $1+cR^D/\mathrm N\mathfrak p$ for any translated residue class.
  [IdealPair](SarnakK/IdealPair.lean) bounds a pair of rows by one hit
  when the product norm exceeds the norm of every site difference.
  [ProductRows](SarnakK/ProductRows.lean) also treats products sharing
  factors. These proofs do not require distinct residue characteristics.
* [CellLaw](SarnakK/CellLaw.lean) normalizes the two marked labels in a
  cell and proves the conditional symmetry. [SlotScale](SarnakK/SlotScale.lean)
  bounds the variance of the mark product in every public residue fiber,
  with the two slot sizes of the manuscript. It assumes the prime cells,
  their norm ranges, total masses and small-cell bounds are available.
* [WordEnvelope](SarnakK/WordEnvelope.lean) maximizes the signed error
  difference over every record and every real upper word at a fixed
  residue vector. This permits arbitrary dependence of the word on
  the marks. For $N$ sites, $M$ top prime ideals of norms in $[P,2P]$
  and weight cap $B$, [OrdinaryObservation](SarnakK/OrdinaryObservation.lean)
  gives $C=2(1+c)B$ and $b=4BP^2/(NM)$ under the stated separation and
  size conditions. [PublicObservation](SarnakK/PublicObservation.lean)
  allows the hypothetical rows to depend on finer public information.
  [RecordCost](SarnakK/RecordCost.lean) derives vanishing error from
  explicit growth conditions on $B,P,N,M$ and the record count.
* [IdealEraseTime](SarnakK/IdealEraseTime.lean) proves the mark-deletion
  estimate for a time-dependent measurable dictionary of complex arrays,
  under the uniform conditional residue law and the stated size bounds.
* [FractionalSign](SarnakK/FractionalSign.lean) extends the principal-ideal
  sign to all of $K$, proves the shift and dilation identities, and counts
  the exceptional starts for the zero convention on a finite cylinder.
  [HarmonicDilation](SarnakK/HarmonicDilation.lean) gives the exact
  change of variables on arbitrary finite harmonic windows and the
  prime prediction inequality for an equivariant target.

## Cited results and internal applications

The entry point [`both_of_interval_and_rows`](SarnakK/CitedInputs.lean)
keeps the interval inverse theorem explicit and uses the same test family
in the short-box argument and the ordinary-law argument. The two counting
inputs occur inside the witness for the selected windows. They would be
false if imposed on arbitrary subsets or arbitrary thin domains. No paper
reference creates a proof constant. The Lean results in this section are
implications from the stated specializations.

| Source and scope | Explicit statement used here | Internal proof |
| --- | --- | --- |
| Green–Tao–Ziegler, [Annals 176 (2012)](https://arxiv.org/abs/1009.3998), and Leng–Sah–Sawhney, [Theorem 1.2](https://arxiv.org/abs/2402.17994), on an integer interval. At order two use Fourier analysis. | [`IntervalInverse W s`](SarnakK/DigitInverse.lean) requires a positive correlation, uniform in the length, for real bounded inputs. | [DigitMap](SarnakK/DigitMap.lean) encodes a box in base $4H$. [IntervalLift](SarnakK/IntervalLift.lean) matches the unnormalized cube sums. [DigitInverse](SarnakK/DigitInverse.lean) controls the ratio of cube counts and pulls a test back to the box. |
| Mitsui's prime element theorem as stated in [Kai's notes, Theorem 1.2.1](https://arxiv.org/abs/2209.11816), with a fixed modulus and a dilated positive-volume convex window. | [`LogPrimeAsymptotic`](SarnakK/CitedInputs.lean) asks for a positive limit of the sum of log norms divided by $P^D$ on the actual prime elements. | `OrdinaryRows.count` turns the logarithmic sum into a cardinality lower bound using the window's upper norm bound. [MitsuiScale](SarnakK/MitsuiScale.lean) deduces divergence, normalization and coprimality for distinct principal prime ideals. |
| Kai, [Theorem 12.1 and Remark 12.2](https://arxiv.org/abs/2306.16983), applied to the ring of integers in a fixed integral basis. | [`KaiVolumeCounts`](SarnakK/KaiVolume.lean) requests the volume main term with little-o remainder at fixed sieve cutoff. Geometry is separate in `KaiVolumeGeometry`. | [KaiForms](SarnakK/KaiForms.lean) and [KaiVolume](SarnakK/KaiVolume.lean) check the dimensions and finite indices, and pass from volume to a lattice average. [KaiNormalization](SarnakK/KaiNormalization.lean) proves the residue density, including its square on the product domain. |

### Hecke hypothesis

The manuscript keeps $(H_K)$ in its main statements.
[Hecke.lean](SarnakK/Hecke.lean) packages the conclusion of
[`heckeL_zeroFree` in the upstream solution](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/Solution/HeckeSevenEighthsSolution.lean)
for a fixed field and quantifies over all unitary characters.
The character and coefficient definitions and the conclusion were
compared at that revision, including the simple pole on $\Re s=1$,
absolute-norm Dirichlet series on $\Re s>1$, and zero-free region
$\Re s>7/8$ away from the pole. This was a source comparison.
The project does not import the upstream proof.

[HeckeRegular](SarnakK/HeckeRegular.lean) applies the hypothesis to
each character. It cancels the possible simple pole, splits the negative
logarithmic derivative and keeps the original Dirichlet series.
Zeros of the regularized function have distance at least $1/100$
from the shifted line. [HeckeContour](SarnakK/HeckeContour.lean)
shifts the regular part from $2$ to $7/8+1/100$ with explicit
vertical integrability and horizontal decay hypotheses.

[HeckeLocalZeros](SarnakK/HeckeLocalZeros.lean) bounds the number of
nearby zeros, with multiplicities, by five times the sum of the real
parts of their reciprocal differences at real part two. Under explicit
bounds for this sum and the remainder of the partial fraction formula,
[HeckeShiftBound](SarnakK/HeckeShiftBound.lean) derives the regular
integral estimate from four powers of decay of the weight. In particular,
[HeckeDecay](SarnakK/HeckeDecay.lean) supplies vertical integrability,
decay on the horizontal sides and the exponent of the shifted line.

[PoleRectangle](SarnakK/PoleRectangle.lean) computes the contribution
of a pole by integrating logarithm branches along four sides.
[WeightedPole](SarnakK/WeightedPole.lean) removes the singularity in the
difference quotient of the weight. [ShiftPole](SarnakK/ShiftPole.lean)
then computes the residue term in the vertical parametrization under
explicit convergence conditions.

[HeckeDerivative](SarnakK/HeckeDerivative.lean) differentiates the
Dirichlet series on the index set of integral ideals using absolute
convergence on a line to the left. [IdealDivisorLog](SarnakK/IdealDivisorLog.lean)
expresses the logarithm of the norm of a nonzero integral ideal as a sum
over positive powers of prime ideals dividing it. [HeckePrimeSeries](SarnakK/HeckePrimeSeries.lean)
uses absolute convergence to exchange these sums, expressing the
negative logarithmic derivative as a series over prime ideal powers.
[HeckePrimeIntegral](SarnakK/HeckePrimeIntegral.lean) gives the
termwise integral on any vertical line of real part greater than one.

[HeckeMellin](SarnakK/HeckeMellin.lean) applies Mellin inversion to
that integral. [PoleBound](SarnakK/PoleBound.lean) supplies convergence
and the error estimate for the polar term uniformly in the height of
the pole. [HeckeSmoothed](SarnakK/HeckeSmoothed.lean) combines this
with the regular part. [MellinRadial](SarnakK/MellinRadial.lean) and
[MellinDecay](SarnakK/MellinDecay.lean) derive fourth-order decay from
a smooth weight supported in a compact subinterval of the positive
axis. The cost uses endpoint integrals for the weight and its fourth
radial derivative.

[HeckeHigher](SarnakK/HeckeHigher.lean) compares each higher power
to a power of roughly half the exponent for the trivial character.
[HeckeRemovePowers](SarnakK/HeckeRemovePowers.lean) sums the comparison,
using the parity of the exponent to make the index map injective.
This gives an error $O_{K,θ}(M(RX)^θ)$ for any fixed $θ>1/2$,
where $M$ bounds the weight and $R$ bounds its support from above.
[SmoothedPrimeIdeals](SarnakK/SmoothedPrimeIdeals.lean) combines these
steps into a conditional prime ideal estimate at the exponent
$7/8+1/100$. It takes an explicit bound for the logarithmic
derivative on the strip. One sufficient input is the pair of local
partial fraction estimates above. [HeckeDisk](SarnakK/HeckeDisk.lean)
and [HeckeGrowth](SarnakK/HeckeGrowth.lean) give another sufficient
input via a holomorphic primitive, Borel–Carathéodory on a disk of
radius $9/8$ and a derivative estimate on a smaller disk. This route
uses a uniform lower bound at real part two and a polynomial upper
bound for the pole-cleared function. [HeckeDistant](SarnakK/HeckeDistant.lean)
compares coefficients with the trivial character and bounds the
logarithmic derivative on the right of real part two.
[HeckeCenter](SarnakK/HeckeCenter.lean) propagates the lower bound
from a distant vertical line back to real part two by bounding the
derivative of the real logarithm of the squared norm. Thus the disk
route still requires the upper growth estimate.

[NormPowerTest](SarnakK/NormPowerTest.lean) tests a putative norm power
on $1+bn$. [ResidueRays](SarnakK/ResidueRays.lean) rounds in the
mixed archimedean space using the integral lattice of the field.
[PrincipalPole](SarnakK/PrincipalPole.lean) shows that an identity with
a norm power on all nonzero integral elements prime to the modulus
forces the frequency to vanish and both the angular and finite
characters to be trivial. These arguments address the principal-ideal
test.

[PoleClassification](SarnakK/PoleClassification.lean) separates the
external norm-character alternative from the zero-free statement.
For a unitary Hecke character, either the coefficient at every nonzero
integral ideal is a single norm power $N(J)^{it}$ or the series has
an entire continuation. The first case follows by specializing
[heckeIdealCoefficient_normTwist](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/HeckeGeneral/Analysis/HeckeSeries.lean)
to the trivial character, using
[primeCoefficient_trivial](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/HeckeGeneral/Analysis/HeckeNormPole.lean)
and the ideal coefficient product. In the other case use
[differentiable_heckeContinuation_of_nonNorm and heckeContinuation_eq_series](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/HeckeGeneral/Analysis/HeckeContinuation.lean).
The translation to the coefficients used here is the same as for
the zero-free input. These results are cited as an explicit hypothesis.
The Lean proof applies the identity theorem to the normalized
continuation, then checks the restriction on principal ideals.

### Class twists and prime generators

[CircleExtension](SarnakK/CircleExtension.lean) constructs integral roots
in the circle and uses divisibility to extend an algebraic character.
[OpenExtension](SarnakK/OpenExtension.lean) proves continuity for an
extension from an open subgroup and descends modulo principal idèles.
[LocalExtension](SarnakK/LocalExtension.lean) proves independence of the
uniformizer at unramified places. [IdeleOpen](SarnakK/IdeleOpen.lean)
and [PrincipalExtension](SarnakK/PrincipalExtension.lean) identify an
open subgroup with arbitrary infinite components and units at all finite
places. Compatibility with the diagonal on this subgroup reduces to
global units. [IdealExtension](SarnakK/IdealExtension.lean) constructs a
representative for each nonzero integral ideal and computes the value
on a principal ideal whenever its prime factors are unramified.

[IdealClass](SarnakK/IdealClass.lean) characterizes the class of a prime
ideal. [IdeleProduct](SarnakK/IdeleProduct.lean) takes the product of
these classes with exponents given by the negative logarithms of the
finite valuations. [PrincipalClass](SarnakK/PrincipalClass.lean) uses
fractional ideal factorization to kill principal idèles. This gives
the map with open kernel in [IdeleClassMap](SarnakK/IdeleClassMap.lean).
[UnramifiedTwist](SarnakK/UnramifiedTwist.lean) and
[TwistCoefficient](SarnakK/TwistCoefficient.lean) pull the class
characters back along this map. Twisting preserves the ramification
test and all principal ideal coefficients.

[ClassAverage](SarnakK/ClassAverage.lean) and
[SmoothClass](SarnakK/SmoothClass.lean) project onto any ideal class.
The normalized average preserves a common absolute error bound.
[ZetaPole](SarnakK/ZetaPole.lean) groups the series by absolute norm and
uses the nonzero Dedekind zeta residue to locate the trivial pole.
[ClassPole](SarnakK/ClassPole.lean) uses the norm-character alternative
and the prescribed values on principal ideals to show that at most one
class twist contributes a pole. A nontrivial finite or angular character
rules out that pole.

In [ClassPrimeEstimate](SarnakK/ClassPrimeEstimate.lean),
`smooth_count_class` gives, with $h_K$ the order of the ideal class group,

$$
\left|\sum_{[\mathfrak p]=c} \log N\mathfrak p\,
 f(N\mathfrak p/X) - \frac{X\,\mathcal M f(1)}{h_K}\right|
 \le \mathrm{classError}.
$$

Here $f$ is smooth with support in a compact subinterval of the positive
axis. The displayed result assumes `Hypothesis K`, `NormAlternative K`
and `DiskGrowth` for the chosen continuations of all class twists.
The two powers of $X$ in the error are $7/8+1/100$ and any fixed
$\theta>1/2$. The accompanying factors are explicit in `classError`.

[GeneratorSum](SarnakK/GeneratorSum.lean) groups prime elements by their
principal ideals. A common radial support makes the ideal sum finite,
even for an infinite family of angular modes.
[GeneratorEstimate](SarnakK/GeneratorEstimate.lean) sums the nontrivial
mode estimates under a fibrewise expansion and a summable error budget.

[UnitFibres](SarnakK/UnitFibres.lean) identifies each nonempty generator
fibre with the full global unit group. If $b^D < rX$, every prime
generator that is a nonunit modulo $b$ has norm below the radial support.
[UnitExpansion](SarnakK/UnitExpansion.lean) then reduces the expansion
to a sum over units for each coprime generator, assuming the original
weight vanishes on nonunits. [UnitMain](SarnakK/UnitMain.lean) treats a
distinguished constant mode with trivial extension and nontrivial
remaining modes. The main term is the Mellin mass of the distinguished
weight multiplied by $X/h_K$.

### Realizing finite and angular characters

[RayOpen](SarnakK/RayOpen.lean) proves openness of the congruence
condition by testing integrality of the finite part of $(u-1)/b$.
[RayUnits](SarnakK/RayUnits.lean) embeds the global residue ring
into the product of the local residue rings at places dividing $b$.
Divisibility of the circle suffices to extend the character along
this injection. [ArchExtension](SarnakK/ArchExtension.lean) pulls
the inverse angular character back at infinity.

[RayLift](SarnakK/RayLift.lean) computes the finite correction on
principal representatives. [RayCharacter](SarnakK/RayCharacter.lean)
constructs a Hecke character from the two factors when their product
is trivial on global units. It proves that the extension is unramified
away from the modulus and has the prescribed principal coefficients.
[RayEstimate](SarnakK/RayEstimate.lean) chooses these extensions inside
the nontrivial residue estimate. The expansion hypothesis only refers
to the original finite and angular factors. The theorem retains the
restriction to the ray subgroup for each class twist so that the finite
modulus and angular character are available in the growth estimate.

[NormOne](SarnakK/NormOne.lean) proves compactness of the norm-one
group modulo the integral units using the bounded part of the fundamental
cone. [NormOneHausdorff](SarnakK/NormOneHausdorff.lean) proves the units
are discrete and closed. [Periodized](SarnakK/Periodized.lean) constructs
the continuous periodization of a compactly supported continuous function
and identifies its values as sums over units. [AngularLift](SarnakK/AngularLift.lean)
normalizes the mixed archimedean vector by its positive radial factor.
[TorsionTwist](SarnakK/TorsionTwist.lean) and [UnitTwist](SarnakK/UnitTwist.lean)
first match the torsion character at an infinite place and then interpolate
on the unit lattice to obtain a compatible continuous angular character.

[CompactFourier](SarnakK/CompactFourier.lean) proves Fourier inversion
on a compact abelian group with probability Haar measure, assuming its
continuous characters separate points and the coefficients are absolutely
summable. Stone–Weierstrass gives uniqueness in the space of continuous
functions. [ModeBudget](SarnakK/ModeBudget.lean) proves an explicit
total error bound from polynomial counts of modes in each shell, linear
growth of the archimedean parameter and decay of the radial weights
and their Mellin costs.

[LogSeparate](SarnakK/LogSeparate.lean) and [AngSeparate](SarnakK/AngSeparate.lean)
separate points on the actual quotient using Dirichlet lattice coordinates
and the phase at each infinite place. [AngularFourier](SarnakK/AngularFourier.lean)
proves the twisted inversion formula. The twist is removed before
periodization and restored after Fourier inversion.

[RadialSlice](SarnakK/RadialSlice.lean) identifies the radial variable
with the scaled ideal norm. [PrimeSupport](SarnakK/PrimeSupport.lean)
proves finiteness of the support on prime generators.
[PrimeExpansion](SarnakK/PrimeExpansion.lean) and
[RadialSupport](SarnakK/RadialSupport.lean) expand the sum over the
associates of each prime generator and recover the same radial support.
[RayBudget](SarnakK/RayBudget.lean) gives both summability statements.
The resulting [smooth_residue](SarnakK/SmoothResidue.lean) estimates

$$
\sum_{(p)\ {\rm prime}}\log N(p)\,\eta(p)\,W(p/Q)
$$

for a nontrivial residue character and a compactly supported continuous
weight in a positive norm annulus. The sum counts elements. Its bound
uses the norm-character alternative, disk growth on each twist,
polynomial shell counts, and smoothness and decay estimates for the
explicit radial Fourier coefficients. The expansion identity is proved
in Lean. [AngularHeight](SarnakK/AngularHeight.lean) measures each quotient
character by the first neighbourhood where it stays within $1/2$
of one. The [compact net](SarnakK/CompactNet.lean) yields a
[Haar volume bound](SarnakK/AngularVolume.lean) for these neighbourhoods.
[Orthogonality](SarnakK/CompactBessel.lean) then gives a polynomial
[bound on the number of characters](SarnakK/AngularCount.lean) of
each height. [CompactDifference](SarnakK/CompactDifference.lean) and
[AngularDecay](SarnakK/AngularDecay.lean) convert quantitative differences
under small translations into coefficient decay. [FourierRadial](SarnakK/FourierRadial.lean) commutes radial
differentiation with the coefficient functional. [MellinSup](SarnakK/MellinSup.lean)
controls the Mellin cost by two uniform bounds, one on the function
itself and one on its fourth radial derivative.
[ProfileBounds](SarnakK/ProfileBounds.lean) and
[profile_estimate](SarnakK/ProfileEstimate.lean) thus require translation
bounds on the periodized function and its fourth radial derivative,
together with smooth dependence on the radius. The order of differencing
is the real dimension of the mixed space plus five.
[ProfileWindow](SarnakK/ProfileWindow.lean) finds a finite set of units
that works for all radii on a compact set of representatives.
[SmoothSlice](SarnakK/SmoothSlice.lean) gives joint continuity of the
radial derivatives, including across zero. [CompactCurves](SarnakK/CompactCurves.lean)
and [ProfileSmooth](SarnakK/ProfileSmooth.lean) deduce smoothness in the
supremum norm from smoothness of the original weight supported away
from norm zero. No choice of
Fourier basis, shell counts or coefficient bounds remains as an input
to this estimate. [MulDifference](SarnakK/MulDifference.lean) controls iterated multiplicative
differences by differentiating along the action on the tangent bundle.
[PhaseLipschitz](SarnakK/PhaseLipschitz.lean) bounds a fixed character near
the identity by estimating a geometric sum. [OrbitBound](SarnakK/OrbitBound.lean)
uses both estimates to prove the translation bound. [ProfileRadial](SarnakK/ProfileRadial.lean)
realizes the fourth derivative as another periodized weight with the same
support restriction.

[FixedPrime](SarnakK/FixedPrime.lean) combines these arguments for a
smooth compactly supported weight on the mixed space whose nonzero
values have absolute norm in a fixed positive interval. The two estimates
use the Hecke hypothesis, the norm-character alternative and a disk
growth bound for the corresponding family. The constants can depend on
the weight and the residue character. The following two results specialize
these estimates in different directions.

* [UniformAngular](SarnakK/UniformAngular.lean) handles a nontrivial
  residue character and arbitrary angular modulation. With $X=Q^D$,
  the constant in the bound for the logarithmically weighted prime
  sum after multiplication by $\log(X)/X$ is independent of both
  characters for $b^D < rX$ and $BT_0 \le X^m$. Here $r$ is the
  lower support threshold. The disk growth exponent and $m$ are fixed.
  [UnitCompact](SarnakK/UnitCompact.lean) interpolates the restriction to
  the units inside a compact family. [UniformTwist](SarnakK/UniformTwist.lean)
  bounds its variation, while [ShiftedExpansion](SarnakK/ShiftedExpansion.lean)
  places the remaining frequency in the Hecke family.
* [PrimeExchanges](SarnakK/PrimeExchanges.lean) constructs a sequence of
  windows of prime elements near the identity. A [smooth bump](SarnakK/PrimeBump.lean)
  yields a strictly positive [angular coefficient](SarnakK/PositiveAngular.lean)
  at radius one and hence a positive [Mellin mass](SarnakK/PositiveMellin.lean).
  [PrimeLimit](SarnakK/PrimeLimit.lean) turns the error bound into a lower
  bound for the sum and [PrimeLower](SarnakK/PrimeLower.lean) retains the
  order of the count after selecting distinct ideals. The resulting
  exchange can avoid any prescribed finite set of sites.

The full prime-sum lemma in the paper also needs the radial modulation,
the larger range of moduli, removal of the logarithmic weight, uniform
control of shrinking boxes and the principal-mode decay.

[ModeSaving](SarnakK/ModeSaving.lean) converts the error budget at
$\theta=3/4$ into $O(X^{-1/10})$ after multiplication by $\log(X)/X$.
Here $BT_0\le X^m$ for a fixed natural $m$, and the profile and disk
bound constants must be uniform in $X$.

[PrincipalModes](SarnakK/PrincipalModes.lean) selects the trivial Hecke
extension for the constant mode, and rules out poles on the other
modes. For the untwisted sum, [untwisted_main](SarnakK/UntwistedMain.lean)
then identifies the main term as the Mellin mass of the constant
coefficient times $Q^D/h_K$. [PrimeSamples](SarnakK/PrimeSamples.lean)
passes from the sum over elements to an exact finite sample.
[SampleTwists](SarnakK/SampleTwists.lean) applies the resulting pair
of estimates to the quotient tests, conditional on the sample and
the weight agreeing and the errors fitting their budgets. This
step still needs the chosen weights and a bound on the main term.
Outside the cutoff regime one must also account for primes omitted at
the modulus.

### Conditions that still need checking on concrete data

* The interval result is used in its qualitative form. Identify the actual
  bounded test class, normalize its Lipschitz functions, and check the
  shift from $[1,N]$ to $[0,N)$, the cube convention and conjugation.
  The coding lemma takes care of the change in dimension. A bound for
  the maximal correlation of **all the pulled-back tests** is a separate
  arithmetic task.
* The prime set must come from the stated window with any boundary
  adjustment justified. Check positive volume, norm bounds, and absence
  of distinct associates. Each mark used by [OrdinaryRows](SarnakK/OrdinaryRows.lean)
  is the ideal generated by the corresponding prime element.
* Kai requires at least two forms, at least two scalar variables, a
  convex domain inside the prescribed coordinate box, and the source's
  coefficient bound. The independent-copy argument handles a single
  vertex. Compare the volume of the substituted domain with its actual
  lattice count and bound its enclosing scale. Arbitrary translates
  are allowed by the finite counting identities. The cited asymptotic
  needs its scale hypotheses checked for each family of translates.
* These consequences only use a **fixed** cutoff followed by an outer
  limit. They do not give the uniform growing-cutoff bound in the
  manuscript's earlier approximation argument.

## Porting the ordinary Chowla argument

The table records the original reductions. Later sections cover [prefix recovery](#prefix-recovery-on-the-ordinary-law) and the [comparison argument](#both-manuscript-conclusions).

The source links pin [Vojdanovski's project](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d).
These are proof correspondences. The integer library is not imported.
Its main theorem has a Dirichlet hypothesis. Its local-to-ordinary
implication is a separate entry point. Using its all-lengths consequence
to prove short-box cancellation would reverse a dependency.

| Integer source under `Chowla/` | Number-field step | Status in this project |
| --- | --- | --- |
| [Minimax.ordinary_of_native](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Minimax/Endpoint.lean), [LocalUniformity.shift_of_native](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Paper/Transfer.lean) | [both_of_separated_and_windows](SarnakK/WindowRecovery.lean) | Conditional composition. Both arithmetic inputs remain explicit. |
| [Direct.exists_native_inverse](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Direct/Inverse.lean) | [IntervalInverse](SarnakK/DigitInverse.lean) | The test family and interval result are parameters. Coding, cube counts and pullback are proved. |
| [Ladder.theta_of_grh](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Ladder/ThetaGRH.lean), [Terminal.terminal_estimate](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Terminal/Proof.lean) | [SparseSeparatedTests](SarnakK/SeparatedTests.lean) | Extraction and separation of centres proved. One lowering step is proved in [DyadicGain](SarnakK/DyadicGain.lean). Iteration, uniform estimates for the terminal ranges and the marked terminal argument remain open. |
| [Law.I_substitute](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Law/Swap.lean), [Law.exists_fit_away](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Law/Omit.lean) | [SwapOrbit](SarnakK/SwapOrbit.lean), [SwapSupply](SarnakK/SwapSupply.lean), [SwapVisible](SarnakK/SwapVisible.lean) | Finite change of variables, prime pairs, and a conditional approximation by exterior observations. The actual limit-law slices still need to be constructed. |
| [Law.Fit.weighted_products](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Law/Products.lean) | [conditional_products_of_approx](SarnakK/ExteriorLimit.lean) | Proved on a finite measure space with exterior approximations. No independence of the signs is assumed. |
| [Prefix.common_band and ordinary_recovery](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Prefix/Ordinary.lean) | [RowFrame](SarnakK/OrdinaryRows.lean), [OrdinaryObservation](SarnakK/OrdinaryObservation.lean) | Observation bounds are proved. Constructing the two compatible dictionaries and choosing the final prime band remain open. |
| [Law.Fit.recoverMean_fin](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Law/RecoverMean.lean), [Law.Fit.wave_jensen](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Law/Jensen.lean) | [RowSample.Good](SarnakK/RowSample.lean), [MixedRows](SarnakK/MixedRecovery.lean) | The selection theorem works with mean losses. The observable fit and test bounds on actual rows are inputs. |
| [Gram.four](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Gram/Four.lean), [Raise.Stage.Valid.raised](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Raising/Single.lean), [Wave.change_one](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Waves/Auxiliary.lean), [Paper.Pigeonhole.marked](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Paper/Pigeonhole/Exit.lean) | [GramSelection](SarnakK/GramSelection.lean), [WeightedDescent](SarnakK/WeightedDescent.lean) | Selection inequalities and iteration are proved. The number-field upper approximants, error bounds and simultaneous prime bands needed by `Preparation` remain open. |
| [Law.marked_identity and product_recovery](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Law/Progression.lean) | [ExteriorWindow.product](SarnakK/WindowRecovery.lean), [PrimeRecord.cancellation](SarnakK/PrimeRecord.lean) | The product follows from a joint pushforward identity and the row estimates. The identity for the actual window must still be established. |

### Why the auxiliary sample matters

The residue modulo the product of the selected prime ideals need not
determine the time or the rest of the process. In [MixedRecovery](SarnakK/MixedRecovery.lean),
the inner average is uniform on that finite quotient. The outer variable
has an arbitrary probability law which can change with scale. To realize
this from a disintegration one must couple the conditional choices over
the finitely many residues and preserve the joint tuple of all shifts.

[ResidueSection](SarnakK/ResidueSection.lean) constructs such a coupling
for a probability law with a uniform finite marginal. Normalize the
restriction to each fibre and take the product over residues. Almost
every sample is a right inverse of the residue map. Integrating the
average of any integrable observable over that random section recovers
its original integral. Apply this at fixed time if the prime amplitude
depends on time. The disintegration in time and measurability in that
parameter still have to be supplied for the number-field process.

[select_path](SarnakK/SamplePath.lean) proves that a persistent bias
would survive on a single path while each of countably many nonnegative
losses goes to zero. At scale $n$ it controls the longest initial segment
of length $k\le n$ whose total mean loss is at most $1/k$, allowing the
empty segment. Every fixed length is eventually admissible. On the chosen
path [RowSample.path_limit](SarnakK/RowSample.lean) gives cancellation.
The [two-band proof](SarnakK/WeightedDescent.lean) is applied to each
integrated test bound before selecting the path. Deterministic records
consume the resulting decay estimates directly.

### The overlap graph

[SeparatedTests](SarnakK/SeparatedTests.lean) keeps a single congruence
class modulo $C h$. The selected centres are separated by $C h$ in
the maximum over embeddings and retain at least a fraction $(Ch)^{-D}$.

For the manuscript's lemma on producing overlaps, the vertices of
[OverlapGraph](SarnakK/OverlapGraph.lean) are pairs of a centre and
a prime label. The graph uses ordered pairs of these vertices.
[OverlapEnergy](SarnakK/OverlapEnergy.lean) opens the weighted second
moment before taking absolute values. If the label sizes lie between
$r$ and $Q$ in every embedding, the support radii are at most $h$, and
the separation $H$ satisfies $4Qh<rH$, each first vertex and second
label allow at most one second centre. The archimedean distance estimate
excludes loops when every conjugate of the centre exceeds $2Qh$ in
modulus. [OverlapCounting](SarnakK/OverlapCounting.lean) bounds the
repeated-label cost and the contribution of weak overlaps. The resulting
inequality keeps the total error of removing the old mark explicit.

[PrimeGraph](SarnakK/PrimeGraph.lean) uses the rational prime below
each element as the label for deletion. For $a$ centres and $N$ prime
elements generating distinct prime ideals, at most $a N D$ active
ordered pairs have matching rational labels. Indeed,
[PrimeFibre](SarnakK/PrimeFibre.lean) bounds each fibre by $D=[K:\mathbb Q]$
using the ramification and inertia identity, and
[OverlapFibre](SarnakK/OverlapFibre.lean) counts possible targets.
[OverlapPhases](SarnakK/OverlapPhases.lean) aligns the opened sums and
preserves both the graph and the absolute mark errors.

Write $W$ for total mark mass, $E$ for an upper bound on the sum of
absolute mark errors, $M$ for an upper bound on one unweighted overlap,
and $\rho$ for a lower bound on each opened row in modulus.
[OverlapExtract](SarnakK/OverlapExtract.lean) and
[OverlapPrune](SarnakK/OverlapPrune.lean) give the following criterion
in `Overlap.prime_core`. With the spacing and support conditions above, if

$$
W\big(E+aNDM+aN^2\tau+2daM\big)<(a\rho)^2,
$$

then more than $2da$ ordered edges survive the threshold $\tau$, and a
nonempty subset of centres has minimum labelled outdegree at least $d$.
The two labels stay attached when computing degrees. The separate
large-centre condition in `primeEdges_geometry` rules out loops.
The required error estimate for nilsequence products, expansion and
arithmetic propagation along these edges remain open.

### Four-step paths

The path argument in the manuscript uses a symmetric nonnegative
matrix $T$ on a finite set with equal point mass $m$ and total mass at
most one. Matrix products include the factor $m$ at each summation.
Suppose $0\le F\le1$, its double integral is at least $4\kappa+h$,
and on every rectangle $S\times Z$ its integral is at most
$\langle 1_Z,T^2 1_S\rangle+\varepsilon$.
[RobustThreshold](SarnakK/RobustThreshold.lean) gives a set of mass
at least $\kappa$ in which every two subsets $S,S'$ of mass at least
$\sigma$ satisfy

$$
\langle 1_S,T^4 1_{S'}\rangle\ \ge\
\big(\max(0,h\kappa\sigma^4/200-2\varepsilon)\big)^2.
$$

[RobustSet](SarnakK/RobustSet.lean) selects a column neighbourhood
with few pairs of low codegree by double counting. [RobustPaths](SarnakK/RobustPaths.lean)
uses the two rectangles cut out by comparing $T^2 1_S$ with $T^2 1_{S'}$.
[RobustComparison](SarnakK/RobustComparison.lean) derives the rectangle
inequality for a factored kernel from bounds on tests of the two-step
error, with a loss equal to the sum of the squared feature norms.
[RobustGram](SarnakK/RobustGram.lean) starts with a Gram representation
of the truncated square $H$. For $s(x)=1+H(x,x)$ it proves that
$F(x,y)=H(x,y)^2/(s(x)s(y))$ lies in $[0,1]$ and
$(\iint H)^2\le (\int s)^2\iint F$. The theorem `paths_of_gram`
combines these estimates with the rectangle comparison and path bound.
[SpectralTail](SarnakK/SpectralTail.lean) derives the rectangle error
from a decomposition of the discarded modes, their Bessel bound and
an upper bound $\delta$ on their squared eigenvalues. The normalized
features contribute at most $1/4$ in total squared norm since
$t/(1+t)^2\le 1/4$ for $t\ge 0$ and the vertex mass is at most one.
Thus `paths_of_tail` has the explicit four-step lower bound
$\max(0,h\kappa\sigma^4/200-\delta/2)^2$.
[WeightedSpectrum](SarnakK/WeightedSpectrum.lean) diagonalizes the real
symmetric matrix $mT$, with $m$ the mass of each vertex. Dividing the
orthonormal columns by $\sqrt m$ gives the expansion relative to this
measure. [SpectralTruncation](SarnakK/SpectralTruncation.lean) proves the
Bessel bound, keeps $|\lambda|=a$ in the main term, and derives the
lower bound $m|V|d^2-a^2$ for the double integral of the retained square
from the row lower bound $d$.

[SpectralAbsorption](SarnakK/SpectralAbsorption.lean) and
[SpectralTrace](SarnakK/SpectralTrace.lean) control the retained trace.
Suppose $0\le T\le C+E$, row integrals are at most one and
$|\langle f,Ef\rangle|\le\epsilon\|f\|_2^2$ for all real $f$.
For $a>0$, $2\epsilon\le a^2$ and $4C\epsilon\le a^4$,
`retained_trace_bound` gives $\sum_{|\lambda_i|\ge a}\lambda_i^2\le 2C$.
The proof tests the error on products of eigenfunctions. It does not
apply an operator bound to the pointwise absolute value of the error.

For a nonempty symmetric graph of total mass at most one,
`paths_of_majorant` now gives the four-step estimate with $\delta=a^2$
provided $a^2\le m|V|d^2$ and
$(1+2C)^2(4\kappa+h)\le(m|V|d^2-a^2)^2$.
The estimate is useful when the expression inside the maximum is positive.
[PrunedPaths](SarnakK/PrunedPaths.lean) bounds the loss on deleting
edges of mass $e$ by $4e$ for a four-step pairing, with the same
measure before and after deletion.

[QuantitativeCore](SarnakK/QuantitativeCore.lean) makes the choice
$\kappa=d^6/(80C^2(1+2C)^2)$ and $\beta=(\kappa^2\sigma^4/400)^2$
explicit. In addition to the cutoff conditions above, assume
$2\epsilon\le d$, $2a^2\le d^3/(2C)$ and
$a^2\le\kappa^2\sigma^4/200$ with positive $C,d,\sigma$.
Then `robust_core` gives one set of mass at least $\kappa$ on which
the four-step pairing for all test sets of mass at least $\sigma$
remains at least $3\beta/4$ after any deletion of edge mass at most
$\beta/16$. The core can depend on $\sigma$ but its mass bound cannot.

[FirstExit](SarnakK/FirstExit.lean) also handles restriction to expanding
neighbourhoods without charging all deleted edges. If the subkernel
agrees with the original kernel between successive layers and every
vertex outside the next layer receives mass at most $t$ from the current
one, the loss after $n$ steps is at most $nt$. Thus `four_after_exit`
preserves $3\beta/4$ when $16t\le\beta$.

[PruningBudget](SarnakK/PruningBudget.lean) accounts for all deletion
rounds together. Each newly removed vertex must have lost at least
$t/2$ of its required degree to external deletions or previously
removed vertices. With cumulative external loss $e$, the small-root
and single-vertex increment conditions in `pruned_mass` imply
$t\mu(R)\le 4e$. The resulting four-step loss is at most
$4(e+2\mu(R))$. Under the explicit error condition in
`pruned_path_floor`, a bound of $3\beta/4$ survives as $\beta/2$.

### Passing from the marked sums to paths

[LabelMultiplicity](SarnakK/LabelMultiplicity.lean) counts ordered label
pairs before projecting to centres. Separation makes the labelling
injective on each row. [LabelKernel](SarnakK/LabelKernel.lean) divides
the degrees by $N^2$ and [KernelCompression](SarnakK/KernelCompression.lean)
restricts the quadratic error to the pruned set by zero extension.
The change of vertex mass from $1/Y$ to $1/L$ multiplies the bounded part
by $L/Y$ and leaves the operator error unchanged. Here $Y$ is the
volume denoted by $Y^D$ in the manuscript.

[PrimeRegion](SarnakK/PrimeRegion.lean) combines the mark-removal
budget and the comparison on the original centres. The output includes
the pruned set, the two vertex classes and four nested layers.
[LiftRegion](SarnakK/LiftRegion.lean) uses separate thresholds
$t_0=d\kappa/100$ and $t_1=\min(t_0,\beta/1000)$. The fourth layer
retains a path floor $3\beta/4$. [LabelledWalks](SarnakK/LabelledWalks.lean)
converts this into an integer count with denominator $LN^8$.
[PrimeWalk](SarnakK/PrimeWalk.lean) recovers the labels and simultaneous
displacement bounds at each step.

[PeelingProcess](SarnakK/PeelingProcess.lean) constructs a terminating
sequence of single-vertex removals. For a fixed external deletion the
intersection of all admissible removal sets is itself admissible.
This gives nested sets through successive rounds. In
[LiftRounds](SarnakK/LiftRounds.lean), a per-round mass loss at most
$\delta$ gives $t_1\mu(R_k)\le 4k\delta$ at every prefix. The initial
two degree thresholds and the path floor are halved just once.
[WalkExceptions](SarnakK/WalkExceptions.lean) then bounds the mass
missed after four strong steps and six weak ones. Its first weak
step uses polarization with the arithmetic mean of the two masses.

[FrequencyRegion](SarnakK/FrequencyRegion.lean) gives a route starting
one step earlier. [EdgeComparison](SarnakK/EdgeComparison.lean)
specifies the frequency space, position characters, weighted prime
amplitudes, smoothing functions and pointwise bounds. Opening the two
labels gives a squared prime sum. Taking the minimum of its spectral
density with the main envelope gives the bounded contribution.
Orthogonality of the larger smoothing weight at distinct centres
controls the remaining quadratic form. If its integral is at most $W$
and the prime error is $\eta$, the operator error with mass $1/Y$
is at most $2\eta^2 W/Y$. Constructing these weights for the actual
archimedean group and proving the prime estimate from the Hecke data
remain open.

### Lattices and simultaneous correction

[ColourMatrix](SarnakK/ColourMatrix.lean) uses two identities for a
matrix family $A$, multiplicativity and $A(n)=n^d I$ for natural $n$.
For $p$ above the rational prime $r$ write $r=ps$. Then
$\det A(p)$ divides a power of $r$. This proves the coprimality
required by [LiftCRT](SarnakK/LiftCRT.lean) for disjoint sets of
colours. [MatrixLift](SarnakK/MatrixLift.lean) constructs vertex
corrections across degrees from compatible local comparisons and
transported edges, and composes them on descending edge sets.

[IntegralForms](SarnakK/IntegralForms.lean) provides a second, direct
model on the integer lattice. Integral additive coordinates generate
the forms under addition and multiplication. Two disjoint substitutions
are inverted together by a scalar Bézout identity in each degree.
[FormRigidity](SarnakK/FormRigidity.lean) extracts a top term by
forward differences on translated progressions. Integrality and a
strict size gap make it vanish. [CommonForm](SarnakK/CommonForm.lean)
then reconstructs the common positive part. [MarkForms](SarnakK/MarkForms.lean)
uses integer rounding and one-variable interpolation to pass from
a fit on a principal sublattice to the inner box. The statement
specifies the radius, multiplication bounds, degree and unscaled
exclusion required for the marking argument.

[TwoStepComparison](SarnakK/TwoStepComparison.lean) treats the order of the
right factors, the central difference formula and uniqueness on an
integral grid. [MiddleWalks](SarnakK/MiddleWalks.lean) counts actual
two-step walks with distinct endpoint colours.
[ClusterCover](SarnakK/ClusterCover.lean) and
[CoverMultiplicity](SarnakK/CoverMultiplicity.lean) bound total
covering size using pair intersections. [LiftDeletion](SarnakK/LiftDeletion.lean)
and [ClusterColours](SarnakK/ClusterColours.lean) control propagation
and the mass lost during a lift. The geometric incidence estimates,
compatible comparisons and choices of the lifting primes still have
to be supplied for the manuscript's polynomial trajectories.

### Closed walks and denominators

[PrimeWalkRows](SarnakK/PrimeWalkRows.lean) retains the labels throughout
the walk count. For a fixed norm ratio in lowest terms, every colour in
a column occurs in that column of a reference walk. A column of length
$\ell$ gives at most $\ell D$ choices per entry for $D=[K:\mathbb Q]$.
[ColumnMultiplicity](SarnakK/ColumnMultiplicity.lean) uses the resulting
$(\ell D)^{2\ell}$ bound to force two walks with the same endpoint and
unequal ratios. [ClosedComparison](SarnakK/ClosedComparison.lean)
telescopes their comparisons including the lattice and the real error.

[EmbeddingPowers](SarnakK/EmbeddingPowers.lean) distinguishes the
eigenvalues by taking norms in a finite overfield.
[MonomialMatrix](SarnakK/MonomialMatrix.lean) deduces a nonzero
determinant given injective monomial coordinates for the substitution.
[TerminalMatrix](SarnakK/TerminalMatrix.lean) uses the adjugate to
split the rational and small terms, and proves an exact edge identity
under a strict contraction bound. [TorusMatrix](SarnakK/TorusMatrix.lean)
passes to the torus and propagates the minimal denominator on the
component of a vertex of maximal order after deleting noninvertible
colours. [OrbitOrders](SarnakK/OrbitOrders.lean) constructs quotient
labels given a compatible action.

[ScalarOrbit](SarnakK/ScalarOrbit.lean) compares the orbit with the
image of the $d$-th power map on scalar units. For odd prime powers
[PowerImagePrime](SarnakK/PowerImagePrime.lean) uses cyclicity, and for
$2^k$ it uses the order of $5$ when the unit group is noncyclic.
[PowerImageCRT](SarnakK/PowerImageCRT.lean) multiplies the image
sizes. [PrimePowerLoss](SarnakK/PrimePowerLoss.lean) absorbs the local
losses outside primes below $(4d)^2$. Together they give
[OrbitSize](SarnakK/OrbitSize.lean), with
$b\le ((4d)^2)^{(4d)^2}|G/H_1|^2$ for an action with the prescribed
scalar restriction.

[MatrixHeight](SarnakK/MatrixHeight.lean) bounds the determinant and
each adjugate row from entry bounds. [ArchScaling](SarnakK/ArchScaling.lean)
uses a fixed injective archimedean coordinate map to control products
and inverse costs. [TerminalColumns](SarnakK/TerminalColumns.lean)
chooses the paths vertex by vertex, bounds all clearing denominators
and shows that the original integer witnesses work on every edge.
The required monomial coordinates and scale inequalities are explicit
inputs to these steps.

### From residue units to a common denominator

[PolynomialEntries](SarnakK/PolynomialEntries.lean) proves congruence
for integral polynomial matrix entries in additive coordinates.
[TorsionAction](SarnakK/TorsionAction.lean) constructs the action
of $(\mathcal O_K/b\mathcal O_K)^\times$ on the $b$-torsion of the
coefficient torus. [ResidueUnits](SarnakK/ResidueUnits.lean) proves
finiteness and invertibility of the unmarked labels. The action is
only needed on this torsion group.

[ComponentDegree](SarnakK/ComponentDegree.lean) bounds the cost of
removing both columns of colours dividing $b$ by
$2D\omega(b)|P|$ per row. [ResidueOrbit](SarnakK/ResidueOrbit.lean)
and [ComponentOrbit](SarnakK/ComponentOrbit.lean) construct the
stabilizer quotient, bound its size and prove the quotient relation
on the very same induced graph that retains the minimum degree.

[QuotientTwist](SarnakK/QuotientTwist.lean) uses inverse labels in
the prime sum to retain the equation $q\xi_x=p\xi_y$.
[QuotientExpansion](SarnakK/QuotientExpansion.lean) sums over all
characters. Only the main term is divided by the order of the quotient.
[TerminalExpansion](SarnakK/TerminalExpansion.lean) gives the bound
on $b(t/4)^2$ from the untwisted smoothing and the bounds on individual
twists. [CommonDenominator](SarnakK/CommonDenominator.lean) restores
the original graph once all orders are below every label colour, and
takes the product of the orders at **one** root across all degrees.

[QuotientCharacter](SarnakK/QuotientCharacter.lean) extends the inverse
quotient character by zero on nonunits. [NonunitCost](SarnakK/NonunitCost.lean)
charges the exceptional terms by $D\omega(b)$ times the uniform amplitude
bound, for a prime family with distinct principal ideals.
[TwistSeparation](SarnakK/TwistSeparation.lean) derives integrability and
twisted separation from uniform bounds and complex orthogonality.
[ResidueTwists](SarnakK/ResidueTwists.lean) supplies the character
hypotheses of the terminal expansion estimate from a prime-sum bound
on the full residue ring and the stated geometric conditions.

The application still needs the actual smooth weights, the estimates
for the twisted prime sums under the Hecke hypothesis, the substitution
matrices for the polynomial trajectories and the simultaneous choice
of admissible scales. In particular the finite group argument on its
own gives no estimate for a Hecke prime sum.

### The two-prime exchange

Choose a finite set of queries $J$ avoiding zero, then choose the
primes. For distinct prime ideals $(p),(q)$ of sufficiently large
norm the transformed queries $(p/q)J$ miss the prescribed finite
forbidden set. The cutoff uses denominators of the finitely many
ratios, also for nonintegral queries. A geometric sequence of prime
windows supplies arbitrarily large reciprocal mass $m=\sum 1/\mathrm N(p)$
under the stated Mitsui lower bound, norm bounds and uniqueness within
each window.

The exchange sends $D_p x$ to $D_q x$. The two prime signs cancel.
The right slice costs $\mathrm N(q)/\mathrm N(p)$, bounded by the
fixed window ratio. [ExchangeMoments](SarnakK/ExchangeMoments.lean)
gives the left variance bound $\ell(I)/m$ and the right second moment
bound $\ell(J')(1+1/m)$ under the uniform residue marginals on the
respective windows. [SwapSlice](SarnakK/SwapSlice.lean) controls the
error of the clipped predictor. [SwapVisible](SarnakK/SwapVisible.lean)
gives exterior approximation when the slice data and convergent cylinder
fits have been supplied. The finite-orbit calculation does not assert
pointwise equivariance of a conditional expectation defined only almost
everywhere in a limiting law. The initial dictionary in the manuscript
also uses the divisor construction separately from this exterior step.

[SliceTransfer](SarnakK/SliceTransfer.lean) derives the moment bounds
and integrability of the mark sums from the two uniform residue laws.
For a cylinder fit of squared error at most $\eta^2$ on the larger
window and smaller-window mass at most $V^2$, reciprocal mass at least
$\max(1,V^2/\eta^2)$ suffices. The theorem `approx_of_exchange` still
requires actual dilation slices, measurable cylinder fits and mixed
integrability for the process.

### From separated boxes to prime marks

[SeparatedPacking](SarnakK/SeparatedPacking.lean) phases each of the
separated local tests so their correlations contribute with the same
sign to one harmonic pairing. On a small box the new test is either
zero or part of a single original test.
[HarmonicMarkTransfer](SarnakK/HarmonicMarkTransfer.lean) inserts two
prime marks and selects a group of primes that retains the correlation.
[SmallMarkTransfer](SarnakK/SmallMarkTransfer.lean) proves both required
second-moment bounds under explicit norm, mass and distinctness
conditions. [BoxResidue](SarnakK/BoxResidue.lean) sandwiches the count
in a translated cube between two volumes divided by the index.
[BoxMarkCounts](SarnakK/BoxMarkCounts.lean) applies the bound to one or
two prime ideals. [MarkSquare](SarnakK/MarkSquare.lean) expands the
square and separates the diagonal terms. Positivity permits bounding
the harmonic moment on an annulus by a sum over a larger cube in
[AnnulusMoment](SarnakK/AnnulusMoment.lean). The resulting estimate in
[AnnulusMarkSquare](SarnakK/AnnulusMarkSquare.lean) is uniform over
the prime lists once the tolerance is fixed. The proof of [dyadic_gain](SarnakK/DyadicGain.lean) chooses
two bands of prime elements. [DyadicMass](SarnakK/DyadicMass.lean)
uses a lower count at each scale to build up enough reciprocal
mass. [DyadicDisjoint](SarnakK/DyadicDisjoint.lean) keeps the ideals
distinct across the union and [DyadicIndices](SarnakK/DyadicIndices.lean)
places the bands at powers of the short side. The second mark remains
close to one on all the smaller annuli involved in
[DyadicTransfer](SarnakK/DyadicTransfer.lean). The zero values created
by failed divisibility in the definition of `quotient` are accounted for in
[DyadicSupport](SarnakK/DyadicSupport.lean).
[LowerCancellation](SarnakK/LowerCancellation.lean) bounds the
second moment of a lowered test from below. [RemoveLastMark](SarnakK/RemoveLastMark.lean)
controls the change in the pairing upon discarding the final mark.
[OrderedLevels](SarnakK/OrderedLevels.lean) iterates the exact lowering
identity at any fixed height and permits selection of the second prime
box after fixing the terminal test. [TotalPair](SarnakK/TotalPair.lean)
proves the support-independent lowering and linearity identities for
finitely supported tests.

In degree $d$, if the local correlation exceeds $\rho$ on a separated
family of size at least $\delta(X/H)^d$, the new real pairing is at least
$\rho\delta/(8L^d)$. Here $L$ is the original annulus parameter. The
family of prime generators is supplied by
[hecke_dyadic_gain](SarnakK/PrimeBias.lean) under the same analytic
hypotheses as the prime exchanges. For every fixed integer $k\ge 1$
the selected prime scale $P=2^i$ satisfies
$P^k \le H < (2P)^{kD^2}$ for a fixed $D>1$ chosen before $k$.
The separation constant is chosen before $\delta$.

[LoweredDecay](SarnakK/LoweredDecay.lean) gives a sufficient upper bound
for these pairings. The proof of `both_of_lowered_and_windows` reduces
the two goals to this bound with a suitable prime family, the interval
inverse statement and the ordinary window construction. Proving the
bound, including the remaining propagation and terminal estimates,
and constructing the windows remain open.

### Finite levels and the raising estimate

[LevelRecovery](SarnakK/LevelRecovery.lean) gives a conditional route
to both conclusions. Its arithmetic step keeps both prime marks in
the correlation from [DyadicTransfer](SarnakK/DyadicTransfer.lean).
The theorem `sparse_of_levels` in [DyadicLevels](SarnakK/DyadicLevels.lean)
derives sparsity on separated centres from the prime supply and the
construction of test families. The powers of two and the two ranges
of prime indices can depend on the accuracy and the original side
sequence. The ranges must work uniformly over local tests.

For the harmonic pairing define $E(A)=\sum_n |A(n)|^2/\mathrm N(n)$,
with zero contribution at the origin. Let $U$ be the signed lowering
operator. [TestEnergy](SarnakK/TestEnergy.lean) expands $E(A-tUC)$
using the real inner product. [ScoreStep](SarnakK/ScoreStep.lean)
uses exact changes of the normalized pairing at the three candidate
tests. [InteriorDescent](SarnakK/InteriorDescent.lean) derives

$$
E(UA)\le E(A)+2\varepsilon^2
$$

from the raising inequality and the nonnegativity of $E(A-UC)$.
At unit energy, dividing the lowered test by two allows another descent.
At most $J$ extra budget steps therefore give a bound $2^j B$ at level
$j<J$ from the level-zero bound $B$. [MarkedEndpoints](SarnakK/MarkedEndpoints.lean)
derives $B=2(M+1)$ when the bottom window has harmonic mass at most
$M^2$ and the second mark has centered squared norm at most one.
[LevelParameters](SarnakK/LevelParameters.lean) chooses the score
parameters for any fixed $J\ge 2$, input norm bound and target.
[MarkedAmplification](SarnakK/MarkedAmplification.lean) selects a first
prime piece before iterating and a second piece at the top endpoint.

For distinct generated prime ideals, [PrimeAdjoint](SarnakK/PrimeAdjoint.lean)
identifies the real inner product of two prime pushes with the inner
product of the opposite pullbacks. [AveragedAdjoint](SarnakK/AveragedAdjoint.lean)
computes the diagonal discrepancy of the two squares exactly.
[MarkedJensen](SarnakK/MarkedJensen.lean) bounds $E(UC)$ by the
pairing of $C$ with its divisor-marked version. After subtracting the
full push diagonal, [RaisingError](SarnakK/RaisingError.lean) bounds
the residual diagonal by the largest prime weight times the largest
pullback energy.

**Remaining inputs.** `DyadicLevels` asks for a direct construction
at the original scale. It is a sufficient condition. The manuscript
also changes scales before the last finite iteration. No equivalence
between these constructions has been proved here. One still needs
admissible approximants with the two first moment estimates, the
off-diagonal energy estimate and the required support and cost bounds,
as well as cancellation on each terminal box. The interval inverse
theorem, the analytic prime supply and the joint prediction comparison
remain hypotheses of `both_of_levels_and_rows`.

### Stationarity and the exterior observations

[OrdinaryStationarity](SarnakK/OrdinaryStationarity.lean) proves the
translation identity for limiting cylinder integrals and the time-weighted
residue calculation. [WindowConstruction](SarnakK/WindowConstruction.lean)
pulls back exterior conditional expectations under reindexing and under
a weighted restriction to a visible slice. Its construction
`ExteriorWindow.ofStationary` propagates the approximation at the
origin to the other sites.

[CompactOrbit](SarnakK/CompactOrbit.lean) retains all field-indexed
signs and the integral coordinates modulo every positive integer.
[EmpiricalWindow](SarnakK/EmpiricalWindow.lean) weights each sample in
a fixed Jordan region by the reciprocal of the dilation volume.
[EmpiricalLimit](SarnakK/EmpiricalLimit.lean) uses compactness of the
space of finite measures of bounded mass. It works with any ultrafilter
refining the tails of the sequence. No division by the volume or point
count is necessary. [StationaryLimit](SarnakK/StationaryLimit.lean)
gives invariance under every integral shift.

[CompactLimit](SarnakK/CompactLimit.lean) identifies the moments of the
sampled law with the limits of the actual averages.
[LimitSigns](SarnakK/LimitSigns.lean) shows that almost surely every
sign has absolute value one. [CompactResidues](SarnakK/CompactResidues.lean)
proves uniformity of each finite residue marginal.
[SampledWindow](SarnakK/SampledWindow.lean) extracts the approximation
along ordinary indices when the conditional expectation at the origin
can be approximated with each other site omitted.

This compact model has integrated out the time variable on a fixed
region. [EmpiricalRecovery](SarnakK/EmpiricalRecovery.lean) gives a
sufficient condition for the window input on this model. Proving
`OriginApprox` and the joint comparison to the mixed prime rows
in `SampledRows` remains open. There is also a time-resolved construction below.

### Time, dilation and prediction on the sampled law

[TimedLimit](SarnakK/TimedLimit.lean) also keeps the real coordinate
$t=e(n)/R$. For a bounded window, its closure times the compact
arithmetic state space is compact. The argument allows the same
ultrafilter on all the windows at once.
[TimedStationarity](SarnakK/TimedStationarity.lean) freezes time during
translation of the arithmetic data. The error for joint continuous tests
is estimated on a compact neighbourhood of the original region.

For nonzero $a$, [TimeMultiplication](SarnakK/TimeMultiplication.lean)
extends multiplication to a real linear homeomorphism.
[OrbitDilation](SarnakK/OrbitDilation.lean) acts on residues and signs
and [OrbitQuotient](SarnakK/OrbitQuotient.lean) reads the ideal
divisibility slice continuously from one finite modulus.
[TimedDilation](SarnakK/TimedDilation.lean) proves that multiplication
pushes the limit on the inverse window to the restriction on that
slice. The normalization in this statement is $R^{-d}$ per lattice
point. Converting to the harmonic normalization introduces a factor
of the absolute norm of $a$.

[TimedBase](SarnakK/TimedBase.lean) records what is visible without
the signs. Residues in an arbitrary product state can be inconsistent.
[UndoDilation](SarnakK/UndoDilation.lean) recovers modulus $m$ from
modulus $mN(a)$ after multiplication on the arithmetic orbit, then
almost surely under its limit. [ExteriorPullback](SarnakK/ExteriorPullback.lean)
uses equality of the two observations almost everywhere to compare
conditional means. This yields the translation and dilation formulas
for the actual conditional means in [PredictionLaw](SarnakK/PredictionLaw.lean).
[PredictionProduct](SarnakK/PredictionProduct.lean) treats the even
product on a divisibility slice.

[TimedMoment](SarnakK/TimedMoment.lean) identifies the ordinary moment
with a product of conditional means assuming the exterior approximation
at the origin. [TimedRecovery](SarnakK/TimedRecovery.lean) separates
the approximation (`OriginRecovery`) from the construction and fitting
of common prime rows (`PredictedRows`). The latter remains open.

### Recovering the origin from prime pairs

[PrimeRecovery](SarnakK/PrimeRecovery.lean) proves
`origin_of_prime_windows`. On the time-resolved model, the same
prime supply that gives dyadic lowering implies `OriginRecovery K`.
The hypothesis in `hecke_origin` retains the norm-character alternative
and a disk growth estimate for the specified angular family.

1. [TimedBalance](SarnakK/TimedBalance.lean) controls multiplication in
   integral coordinates. A single larger Jordan region works for
   every pair in the selected neighbourhood at the same scale.
   [TimedNull](SarnakK/TimedNull.lean) packs disjoint lattice cells
   next to compact null sets. [TimedRestrict](SarnakK/TimedRestrict.lean)
   uses this bound to restrict the measure and its conditional means.
2. [TimedCylinder](SarnakK/TimedCylinder.lean) approximates the origin
   prediction on the larger region in mean square, using the full
   time and residue data and finitely many signs away from zero.
   The paired primes are chosen **after** those sites are known.
3. [TimedMove](SarnakK/TimedMove.lean) recovers the new time and residues
   on the left slice. [TimedExchange](SarnakK/TimedExchange.lean)
   replaces a sign at a site $j$ by the sign at $(p/q)j$. The two
   Liouville factors agree. Volume normalization gives a comparison
   of the two error integrals with constant one.
4. [TimedResidue](SarnakK/TimedResidue.lean) identifies the uniform
   ideal quotient and proves compatibility of its projections.
   [TimedVariance](SarnakK/TimedVariance.lean) uses the common product
   ideal to control both sums of marks. [BoundedExchange](SarnakK/BoundedExchange.lean)
   and [TimedApproximation](SarnakK/TimedApproximation.lean) use
   these bounds to construct an exterior approximation avoiding any
   prescribed finite set of field sites.

#### The exterior lemma on a bounded Jordan window

The theorem [TimedSamples.exterior_law](SarnakK/ConditionalWords.lean)
uses `PrimeWindows K` and a timed sample limit on an ultrafilter tending
to infinity. It gives both conclusions of the manuscript's exterior
lemma on this window. The law is finite and need not have mass one.

* [FiniteExterior](SarnakK/FiniteExterior.lean) carries the whole
  forbidden set through stationarity.
  [FieldExterior](SarnakK/FieldExterior.lean) represents a field shift as
  $a/b$, transports the window by $b$, and pulls the numerator's
  prediction back from the divisibility slice. In particular the
  exterior measurability statement holds at every $i\in K$.
* [FiniteProducts](SarnakK/FiniteProducts.lean) gives mixed moments
  after deleting arbitrary finite supersets of the queried indices.
  [PredictionField](SarnakK/PredictionField.lean) passes to the field
  generated by time, all residues and all predictors. The proof uses
  countability of $K$ to choose a simultaneous measurable version.
* [ConditionalWords](SarnakK/ConditionalWords.lean) expands affine
  products over the powerset of the queried sites. For any finite
  $S\subset K$ and any choice of signs on $S$, the conditional
  probability of that word is $\prod_{i\in S}(1+\sigma_i F_i)/2$.
  This includes the empty word and words of odd length.

#### Sampling the initial dictionary

The finite sampling step has a deterministic decoder.
[MaskCode](SarnakK/MaskCode.lean) stores at most $m$ labelled locations
from a finite ambient set $V$. [SampleDictionary](SarnakK/SampleDictionary.lean)
uses the variance bound in [Sampling](SarnakK/Sampling.lean). Each record
specifies the active rows, eligible sites, retained divisors and a rule
depending only on the queried signs. The dictionary is fixed before
reading those signs.

For a finite nonempty record type $T$, the number of words is at most
$|T|(2|V|+1)^m$. [MeasurableDictionary](SarnakK/MeasurableDictionary.lean)
bounds the logarithmic cost and gives a measurable choice with weighted
squared error at most $2E$ relative to the truncated average, provided
the size and variance bounds in `measurable_dictionary` hold.
Constructing the arithmetic records and proving their asymptotic cost
and truncation error remain separate obligations.

#### Selecting messages by entropy

[EntropySelection](SarnakK/EntropySelection.lean) proves the variational
step with zero total cost and zero initial potential allowed.
[MessageEntropy](SarnakK/MessageEntropy.lean) instantiates it on finite
public fibers. It defines the posterior on each observed message tuple,
proves normalization on positive-mass fibers and bounds conditional
entropy by the log of the alphabet size. One fixed set of revealed
messages then satisfies both the budget and the weighted bound for
the sum of entropy decrements.

[PosteriorTest](SarnakK/PosteriorTest.lean) identifies the decrement
under a refinement with the mean relative entropy of the two posteriors.
[FinitePinsker](SarnakK/FinitePinsker.lean) bounds the squared unhalved
variation by twice the relative entropy.
[EntropyProjection](SarnakK/EntropyProjection.lean) combines these results
in `select_projections`. The same revealed set gives the weighted
mean-square gain bound $2J_*$ for every family of bounded readings.
[PosteriorCovariance](SarnakK/PosteriorCovariance.lean) projects one
centered reading onto the field enlarged by the other message.
[MessagePairs](SarnakK/MessagePairs.lean) bounds the resulting weighted
pair sum by $4\beta + \sqrt{8J_*}$ when the total mass is at most one,
the diagonal mass is at most $\beta$, and each off-diagonal pair mass
is bounded by the corresponding public weight.

[RowLoss](SarnakK/RowLoss.lean) expands the squared error with pair
weights $m_v q_d(v)q_j(v)$ and proves the diagonal bound.
[MessageError](SarnakK/MessageError.lean) supplies Jensen and the
weighted triangle inequality. The finite theorem
[entropy_step](SarnakK/EntropyStep.lean) gives the error bound
$e+2\sqrt{\beta}+(8J_*)^{1/4}$ for an output in $[-1,1]$ determined by
the public atom and the selected messages. The choice of messages is
uniform in the bounded readings and the target. The finite formulation
uses normalized laws on public fibers and absorbs the public probabilities
into the site masses. The application to the arithmetic rows and the
limit passage still have to be supplied.

The new reduction `both_of_prime_windows` keeps the prime supply,
the lowered cancellation estimate, the inverse theorem on intervals
and the joint dictionary and prime-row comparison as explicit inputs.
The finite cylinder approximation alone provides no bound on the
number of words required for the latter comparison.

## Open obligations

This section concerns the earlier window and record formulations. For the
joint theorem, see [current proof status](#current-proof-status).

The [window formulation](SarnakK/WindowRecovery.lean) uses the cited
interval input, `SparseSeparatedTests` under the Hecke hypothesis,
and `WindowRealization`. The last condition includes the finite-window
limit law, exterior approximations, the joint pushforward on the specified
sites, the actual dictionaries and their two-band estimates. It also
requires applying the counting inputs at the chosen windows. These are
substantial open mathematical tasks.


The all-orders path in [RecordRecovery](SarnakK/RecordRecovery.lean)
has two explicit inputs.

1. Prove `FixedSide e s` under the Hecke hypothesis for each $s\ge 2$.
   This includes the number-field rigidity and propagation steps used
   to rule out a persistent short-box bias.
2. Prove `RecordRealization K` from the ordinary limit law. For any
   requested cutoff tolerance and sequence of scales, construct a
   subsequence, a common dictionary and an exterior product approximating
   the ordinary moment. Supply the fits on the base box and the shifted
   sites, and the two-band upper approximations for each test class.
   For a law with additional randomness, the window formulation above
   suffices. It does not require a single deterministic path to
   reproduce the average of the process.

See [cited results and internal applications](#cited-results-and-internal-applications)
for the precise input statements and the checks still needed.

**What is proved for such records.** [WeightedDescent](SarnakK/WeightedDescent.lean)
derives a squared norm decrement $\delta^2/(32M)$ from separate upper
approximation estimates and iterates it. [WordLimit](SarnakK/WordLimit.lean)
uses the weighted estimate, the fit and one test per deterministic
word to remove the first mark. [PrimeRecord.cancellation](SarnakK/PrimeRecord.lean)
uses the prime estimate and deletes the second mark on the whole
product. [ProductFit](SarnakK/ProductFit.lean) replaces the shifted
factors with the exterior values at a cost bounded by the sum of the
one-site errors. The subsequence argument in `even_of_records` then
gives ordinary even Liouville moments.

The fixed-order alternative in [AllLengths](SarnakK/AllLengths.lean)
uses `CylinderRecovery K`. It retains a periodic character and permits
$2\le k\le s+1$.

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
* [Vlado-V/ordinary-chowla at eb022d3b](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla.lean)
  proves `Chowla.shift_chowla` and `Chowla.all_lengths` on the integers
  under `DirichletGRH`. See the [proof guide](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/PROOF.md).
  Its ordinary-law and dictionary arguments inform the organization here.
  In this project the sign counts prime ideals with multiplicity. The
  interval lengths become integral cubes, and separate prime ideals
  over one rational prime can occur in the same CRT calculation.
  The integer declarations are not imported as number-field results.
* This Lean extension was developed with Codex. The [Apache-2.0 license](LICENSE)
  in this directory covers the code here.

## The source-window reduction

The build at [4692c35](https://github.com/hxypqr/sarnak-number-fields/commit/4692c35a871753a04b9225c86143fae154bddcb5)
passed [CI and the audit](https://github.com/hxypqr/sarnak-number-fields/actions/runs/49724522788)
for 2,501 declarations. The audit checks the proof of each implication.
Its hypotheses remain explicit.

[Hecke.both_of_cofinal_inverse](SarnakK/WaveRestriction.lean)
concludes `Theorem12 K ∧ Theorem11 K` from six inputs. Three describe
specializations of external results. They are stated as propositions.

* The one-dimensional interval inverse theorem for a fixed family of
  witnesses at a cofinal set of orders. [InverseOrders](SarnakK/InverseOrders.lean)
  supplies the order comparison.
* The prime element asymptotic [MitsuiBalls](SarnakK/PrimeBall.lean)
  for every fixed ball, counting every generator in its dilation.
* The fixed-class linear forms estimates [CentredCounts](SarnakK/CentredVolume.lean)
  including a two-copy count used for a single form.

The other three inputs require internal work under the zero-free hypothesis.

* [BallSupply.WaveCells](SarnakK/HeckeBridgeWaves.lean) asks for a tower
  of tests on biased cells, including terminal cancellation and rounded
  lifts for bounded-cost combinations at intermediate levels.
* [PrefixRecovery](SarnakK/PrefixBridgeRecovery.lean) asks for dictionaries
  with a common observation and controlled prefix errors. [SourceRecovery](SarnakK/SourceRecovery.lean)
  uses one source window of radius 3B. [SourceEstimate](SarnakK/SourceEstimate.lean)
  converts the mean error over prime labels into the marked error.
* [FiniteWeightedSigns](SarnakK/SignBridgeWindow.lean) asks for a finite
  arithmetic estimate allowing a different test at each centre.

The [initial dictionary](SarnakK/SeedLaw.lean) is one step toward the
second input. A finite record, its decoding rule and a truncation error
bound give a measurably selected word on the ordinary law.
[SeedTruncation](SarnakK/SeedTruncation.lean) retains the original
divisor count. The construction at the required scales and its iteration
through the entropy and observation steps still have to be established.

## A finite seed and the two observation levels

The [local and CI checkpoint](https://github.com/hxypqr/sarnak-number-fields/actions/runs/49732335014)
at [a1faeb8](https://github.com/hxypqr/sarnak-number-fields/commit/a1faeb850929ef7f00ab1b0acafd803da01ea3f0)
checks 3,544 declarations. The route to the main statements is still
conditional on additional mathematical inputs.

* [SeedObservation](SarnakK/SeedObservation.lean) approximates the
  prediction in mean square using finitely many time tests, residue
  layers and exterior signs. [SeedPayload](SarnakK/SeedPayload.lean)
  bounds the size of a message shared by all sites.
* [SeedOutput](SarnakK/SeedOutput.lean) constructs an entropy word
  on the sampled law under explicit packing and budget inequalities.
  [SeedProductMass](SarnakK/SeedProductMass.lean) evaluates the reciprocal
  mass of an actual family of products, and [SeedBounds](SarnakK/SeedBounds.lean)
  controls both exceptional tails and the cost of omitted queries.
* [LawEntropyTwo](SarnakK/LawEntropyTwo.lean) passes from an initial
  word through a finite schedule to the two observation levels.
  [RowBridgeStage](SarnakK/RowBridgeStage.lean) and
  [PrefixBridgeBuild](SarnakK/PrefixBridgeBuild.lean) give finite
  sufficient conditions for prefix recovery. Constructing compatible
  schedules, windows and prime lists with the necessary quantitative
  bounds remains part of the proof.
* [SignBridgeDirect](SarnakK/SignBridgeDirect.lean) gives the alternative
  endpoint `Hecke.both_of_arithmetic_rows`. The sign input there is
  `ArithmeticSigns`. It still requires a uniform construction of
  weighted rows. The inverse theorem, prime element and linear forms
  inputs, as well as wave propagation and prefix recovery, remain
  hypotheses of this endpoint.

## Prefix recovery on the ordinary law

[PrefixConclusion](SarnakK/PrefixConclusion.lean) proves
`SarnakK.Hecke.prefix_recovery (K) : PrefixRecovery K` for every number
field. The ball supply appearing inside the definition is quantified
there. The theorem has no additional arithmetic hypothesis.

* [SeedInitialDictionary](SarnakK/SeedInitialDictionary.lean) fixes
  the time window and approximant before choosing the prime family.
  At all sufficiently large orders there is an actual initial dictionary
  with simultaneous control of the cap, entropy rate and two losses.
* [SeedSelection](SarnakK/SeedSelection.lean) chooses that dictionary
  and a grid satisfying the hypotheses for the entire iteration.
  [RowBridgeRun](SarnakK/RowBridgeRun.lean) constructs the run on actual
  windows. [PrefixBridgeTail](SarnakK/PrefixBridgeTail.lean) applies
  the two observation levels to obtain a common finite record.
* [PrefixMain](SarnakK/PrefixMain.lean) removes the prefix hypothesis
  from the reduction to both main statements. The remaining inputs
  in `both_of_maximal_harmonic` are the interval inverse theorem at
  cofinal orders, the prime element and linear forms estimates,
  and two internal estimates under the Hecke hypothesis. These are
  maximal decay for the pulled tests and the harmonic sign estimate.
  The latter two estimates remain open in this formalization.

The full build and the declaration audit now run on pushes to
`main` as well as `lean-sarnak-k` when Lean sources or build inputs change.

## The matched-scale reduction

The current entry point is [TowerConclusion.lean](SarnakK/TowerConclusion.lean).
Its theorem `Hecke.both_of_range_rows` proves the implications for both
numbered statements under explicit inputs. A proof for an arbitrary
number field under just the manuscript's Hecke hypothesis remains open.

* [TowerTerminal.lean](SarnakK/TowerTerminal.lean) proves the terminal
  estimate at the double-logarithmic prime scale. The initial angular
  radius, all losses of accuracy, and a common threshold for the
  intermediate lifts are controlled as the number of steps varies.
* [HeckeBridgeBounded.lean](SarnakK/HeckeBridgeBounded.lean) constructs
  bounded mesh sequences. [TowerAssembly.lean](SarnakK/TowerAssembly.lean)
  uses them to prove maximal decay for every fixed initial cut count.
  [SignBridgeEndpoint.lean](SarnakK/SignBridgeEndpoint.lean) handles the
  sign estimate for the same dictionary.
* [TowerRanges.lean](SarnakK/TowerRanges.lean) specifies the remaining
  directional estimate `RangeRows`. The side divided by the prime scale
  is either polynomial in the prime index or at least the prime scale
  times the seventh power of (index + 1). The second input,
  [TowerSmoothMarkedDecay](SarnakK/RaisingBridgeSmoothRate.lean),
  concerns sliding sums with a smoothed second prime weight. Both
  estimates must be supplied for a common affine and phase stable
  dictionary containing the inverse witnesses.
* The external inputs remain explicit parameters. They include the
  interval inverse theorem at cofinal orders, centred linear forms
  counts, and the uniform ball estimate in
  [RowSignMitsui.lean](SarnakK/RowSignMitsui.lean). The latter states
  the open-ball specialization of W. Kai, arXiv:2209.11816, Theorem 1.2.1.
  Its uniform error allows the prime ball to shrink during iteration.

## From the probes to the group and graph estimates

A further reduction is now available in
[TowerKernelConclusion.lean](SarnakK/TowerKernelConclusion.lean).
The theorem `Hecke.both_of_product_kernel` uses a common finite list
of presentations, with coordinate degrees set by their group weights.

* [CornerComplete.lean](SarnakK/CornerComplete.lean) derives a Lipschitz
  estimate for the missing vertex by rounding integer differences in
  triangular coordinates. [CornerGraded.lean](SarnakK/CornerGraded.lean)
  applies this to the whole dictionary. The two algebraic hypotheses
  used here are specified by `Malcev.LatticeLaw`.
* [SignBridgeRangeProbe.lean](SarnakK/SignBridgeRangeProbe.lean) combines
  the short and long side ranges with the same global probe order.
  [RaisingBridgeDeletion.lean](SarnakK/RaisingBridgeDeletion.lean)
  proves the mark deletion step for these cut models.
* Substantial work remains. The new theorem still takes the product
  kernel descent (`ProductKernel`) and exclusion of dense graphs
  (`TowerNoDense`) as inputs. The latter is required under the
  manuscript's Hecke hypothesis. The external interval inverse theorem,
  the coordinate realizations, the two-form prime estimates and the
  uniform prime ball estimate are also explicit premises.
  A successful axiom audit checks the proofs of these implications.
  It does not discharge their premises.

## Conditional conclusion with fixed probe orders

[Hecke.both_of_ordered_models](SarnakK/TowerOrderedConclusion.lean)
proves the conjunction of Theorems 1.2 and 1.1 from the following data.

* `InverseOrders` and `KaiLinear` are quantitative external inputs.
  The order restriction in [TowerOrders.lean](SarnakK/TowerOrders.lean)
  is fixed before the accuracy varies. The prime ball estimates used in
  this implication follow from the linear prime input.
* `Realizes` and `Sized` must connect the inverse theorem presentations
  to the required integral graded models. `Starts` still requires the
  product descent for those models.
* Under the Hecke hypothesis one must establish `LowConductor` and
  `FinalComparisons`. The latter includes the common nilmanifold
  reduction and the high frequency prime estimate.

[GraphTable.lean](SarnakK/GraphTable.lean) bounds the number of
automorphisms arising from a full rank bounded matrix equation.
[SignBridgeGraphHorizontal.lean](SarnakK/SignBridgeGraphHorizontal.lean)
extracts a network after the horizontal exclusions.
[EdgeParseval.lean](SarnakK/EdgeParseval.lean) proves the two-point
Fourier identity used in the expansion estimate. These are intermediate
steps. The full implication from the Hecke hypothesis remains open here.

## Reduction through transport and nested prime balls

[TowerTransportConclusion.lean](SarnakK/TowerTransportConclusion.lean)
contains `Hecke.both_of_transport`. The proof uses the linear prime
input to choose an outer ball and a smaller ball with a thin boundary.
It then applies the following steps.

* [MarkWaveArithmeticStart.lean](SarnakK/MarkWaveArithmeticStart.lean)
  and [HeckeBridgeFlagProper.lean](SarnakK/HeckeBridgeFlagProper.lean)
  reduce the product induction to detection of proper subgroups and
  transport on their projections.
* [RaisingBridgeRegularDrop.lean](SarnakK/RaisingBridgeRegularDrop.lean)
  handles the contribution from windows with a bounded horizontal
  relation and an available lower dimensional model.
* [CharBridgeHigh.lean](SarnakK/CharBridgeHigh.lean) proves the high
  frequency estimate when the large prime exponent is at least 32.
  [CharBridgeConvexity.lean](SarnakK/CharBridgeConvexity.lean) supplies
  the disk bounds from polynomial growth in the analytic conductor.

The theorem still assumes the interval inverse and linear prime inputs,
a bounded-order integral realization, subgroup detection, projected
transport, the norm-power alternative, the conductor estimate and
the regular-window reduction under the Hecke hypothesis. In particular,
the graph comparison, simultaneous lifting and dimension drop must
still be combined to prove the last requirement.

[EdgePointwise.lean](SarnakK/EdgePointwise.lean) and
[EdgeExpansion.lean](SarnakK/EdgeExpansion.lean) develop the spectral
comparison for these graphs. The residue modulus can exceed the prime
scale in [CharBridgeAllAngular.lean](SarnakK/CharBridgeAllAngular.lean).

## Uniform estimates on screened graphs

[EdgeJointScreen.lean](SarnakK/EdgeJointScreen.lean) constructs a rich
graph with the horizontal selection property. The same graph has edge
and twist estimates for every modulus up to a prescribed power of the
ambient scale. This uses the Hecke hypothesis, continuation outside the
norm family and a conductor estimate. [CharBridgeContinuation.lean](SarnakK/CharBridgeContinuation.lean)
records the exact external continuation input and its source.

[WalkTerminal.lean](SarnakK/WalkTerminal.lean) proves that one length
suffices for path counting and determinant bounds in all positive
degrees. [RaisingBridgeNoHorizontalDrop.lean](SarnakK/RaisingBridgeNoHorizontalDrop.lean)
reduces the regular case to windows without a small horizontal
relation by constructing an integral model for the kernel.

[TowerPlaneConclusion.lean](SarnakK/TowerPlaneConclusion.lean) gives
the updated conditional implication. It separates pointwise detection,
vector quotient models, scalar recurrence and the remaining window
reduction. These hypotheses are still explicit. A proof of the complete
window reduction and the realization and analytic inputs is still needed.

## Scalar recurrence and the surviving graph

[TowerScreenedConclusion.lean](SarnakK/TowerScreenedConclusion.lean)
proves `Hecke.both_of_screened`. Scalar recurrence now follows from
the linear prime input by
[CharBridgeRecFinal.lean](SarnakK/CharBridgeRecFinal.lean).
[EdgeModelDrop.lean](SarnakK/EdgeModelDrop.lean) supplies the
graph and uses [WalkGraph.lean](SarnakK/WalkGraph.lean) to obtain
the denominator, counting and rounding estimates for all eligible
subgraphs. The threshold on the modulus exponent is fixed before
the large ambient scale is chosen.

The screened-window implication in this formulation asks for a common
Archimedean correlation or a lower-dimensional family. The later
[joint theorem](#both-manuscript-conclusions) incorporates the comparison step.
The theorem also retains the inverse and linear-forms inputs,
bounded-order realization, graph detection, vector quotient models,
non-norm continuation and the conductor estimate.

## Central factorization and the functional equation

[TowerCentralConclusion.lean](SarnakK/TowerCentralConclusion.lean)
proves `Hecke.both_of_central`. The proof specializes to a field
satisfying the manuscript hypothesis before deriving the quadratic
conductor bound. [CharBridgeConductorProof.lean](SarnakK/CharBridgeConductorProof.lean)
uses the non-norm functional equation and a Rademacher estimate.
[HeckeBridgeRelativeTransport.lean](SarnakK/HeckeBridgeRelativeTransport.lean)
constructs the required vector quotient planes.
[MarkWaveCentralDetection.lean](SarnakK/MarkWaveCentralDetection.lean)
derives Lie detection, hence graph detection, from a one-dimensional
central factorization estimate.

This implication still requires the inverse input and its controlled
realization, Kai's linear forms input, the central estimate in the
specified coordinates, the two analytic inputs above and screened
windows. The subsequent comparison argument deals with the window condition.
The two conclusions are conditional on the Hecke hypothesis as in
[Field.lean](SarnakK/Field.lean).

## From individual inverse witnesses to one graph with both estimates

[TowerPacketConclusion.lean](SarnakK/TowerPacketConclusion.lean)
proves `Hecke.both_of_packets`. Its four non-window inputs are
statements to be supplied separately.

* [RealizeKInverse.lean](SarnakK/RealizeKInverse.lean) takes a
  pointwise interval inverse theorem at cofinally many orders. The
  finite list, graded realization and order bounds follow from
  integral polynomial tables.
* [KaiKMain.lean](SarnakK/KaiKMain.lean) reduces the linear-forms
  input to the fixed integral basis and fixed dimensions in
  [KaiKSimultaneous.lean](SarnakK/KaiKSimultaneous.lean).
* [DetectKIntegral.lean](SarnakK/DetectKIntegral.lean) reduces the
  central estimate to exact integral grids by clearing denominators
  and descending the subgroup, smooth increments and rational part.
* [AnalyticKConductor.lean](SarnakK/AnalyticKConductor.lean) derives
  a uniform conductor estimate from the completed functional equation
  with nonuniform strip growth under the field hypothesis.

The remaining internal input is `PacketWindows`.
[PhaseKReduction.lean](SarnakK/PhaseKReduction.lean) extracts a
single graph supporting all requested terminal walk bounds and
Archimedean packet estimates. The common nonzero vertical mode
and exclusion of horizontal relations refer to the very same family.
Obtaining a common Archimedean witness or a dimension drop from
these data is still required. None of the five inputs is an axiom
of the project.

## Local phase criterion

[TowerLocalPhase.lean](SarnakK/TowerLocalPhase.lean) proves
`Hecke.both_of_local_phase`. The input `LocalPhaseWindows` now asks
for a common real logarithmic row on sufficiently many vertices.
[PhaseKCriterion.lean](SarnakK/PhaseKCriterion.lean) shows how to
use this local conclusion. The proof first keeps individual
correlations, supplies any fixed finite list of simultaneous lifts
on the same graph and converts the approximations into a global
Archimedean witness. The other premises are `FilteredInverse`,
`Kai.Simultaneous`, `MetricCentralEstimate` and `HeckeTheta`.
The analytic step uses the functional equation for a pair of Mellin
transforms. All these premises are visible in the type.

[MixedKObstruction.lean](SarnakK/MixedKObstruction.lean) turns
a dense normalized slab into a nonzero small integral relation
under explicit scale inequalities. [MixedKNoSlope.lean](SarnakK/MixedKNoSlope.lean)
gives the corresponding derivative estimate. Connecting these
statements to all the hypotheses of `GoodPhase`, including extraction
of the polynomial comparisons from the group trajectories, remains open.

## Quantitative comparisons

[TowerComparisonConclusion.lean](SarnakK/TowerComparisonConclusion.lean)
proves `Hecke.both_of_comparisons`. It gives both manuscript statements,
each conditional on the stated zero-free hypothesis, from the filtered
inverse theorem, the simultaneous short-box input in the integral basis,
central factorization in intrinsic coordinates, the two analytic
functional-equation inputs, and `ComparisonWindows`. The proof of [comparison_windows](SarnakK/TowerInternal.lean) below
provides the last condition from the central estimate.

[PhaseKPrepared.lean](SarnakK/PhaseKPrepared.lean) chooses the lifting
losses before the exponent excluding horizontal relations is fixed.
[PhaseKComparisons.lean](SarnakK/PhaseKComparisons.lean) separates a
scalar jet estimate and a two-step obstruction. The latter produces a
forbidden horizontal relation from an approximation by integral rows.
[PlaneKOutcome.lean](SarnakK/PlaneKOutcome.lean) proves the scalar jet
estimate once the lifting output for a common denominator is available.
[RealizeKPairProjection.lean](SarnakK/RealizeKPairProjection.lean)
treats the alternative between a horizontal obstruction on a projection
and a rational graph for the two trajectories.

## Scalar comparison and the first noncommuting layer

[PlaneKWCube.lean](SarnakK/PlaneKWCube.lean) proves the multivariate
Weyl estimate on a cube using weighted differences and induction on
degree. [KaiKBoxScalar.lean](SarnakK/KaiKBoxScalar.lean) applies this
estimate on an edge, and [PhaseKScalarLift.lean](SarnakK/PhaseKScalarLift.lean)
selects a common denominator before simultaneous lifting.
[PhaseKTwoStep.lean](SarnakK/PhaseKTwoStep.lean) reduces the comparison
step to its noncommutative part using that Weyl estimate.

[SkewKQuotient.lean](SarnakK/SkewKQuotient.lean) constructs a two-step
quotient using the first coordinate where the two multiplication orders
can differ. The coefficient of the linear term of the power polynomial
is the logarithm. The antisymmetric difference of its quadratic product
coefficients gives the alternating form. Clearing its denominators
preserves all earlier coordinates and costs at most a fixed power of the
input height. This construction applies to a noncommutative realization
with the specified triangular coordinate law.

## Both manuscript conclusions

The entry for the five-input theorem is [TowerInternal.lean](SarnakK/TowerInternal.lean).
Its theorem `SarnakK.Hecke.both_of_sources` removes the local comparison
hypothesis. It uses the following explicit inputs.

| Input | Role |
| --- | --- |
| [`FilteredInverse`](SarnakK/RealizeKFiltered.lean) | Interval inverse theorem for high Gowers norms |
| [`Kai.Simultaneous (integralCoordinates K)`](SarnakK/KaiKSimultaneous.lean) | Prime correlations in one fixed integral basis |
| [`∀ e s, MalcevCentralEstimate e s`](SarnakK/DetectKMalcev.lean) | Quantitative central factorization on cubes |
| [`NonNormCompletedEquation K`](SarnakK/AnalyticKSource.lean) | Completed Hecke functional equation away from norm twists |
| [`DedekindEquation K`](SarnakK/AnalyticKZeta.lean) | Completed Dedekind zeta equation |

With those inputs the theorem proves `Theorem12 K ∧ Theorem11 K`.
Both assertions retain the manuscript's zero-free hypothesis.
`SarnakK.Hecke.chowla_sarnak_of_sources` takes that hypothesis in its
analytic-germ formulation and returns ordinary affine Chowla and
uniform Sarnak for every integral coordinate system.

[RowsKFixed.lean](SarnakK/RowsKFixed.lean) implements successive
scalar lifts and the last central lift. [KaiKBoxReduction.lean](SarnakK/KaiKBoxReduction.lean)
uses the resulting obstruction to exclude each noncommutative packet.
The proof invokes [PlaneKWCube.lean](SarnakK/PlaneKWCube.lean) for the
other case. The five inputs above are theorem parameters. A successful
axiom audit checks the deductions with these parameters in scope.
