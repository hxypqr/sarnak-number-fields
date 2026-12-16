# Sarnak’s conjecture over number fields

[**Manuscript (PDF)**](Sarnak_Number_Fields_AMS.pdf) · [TeX source](Sarnak_Number_Fields_AMS.tex) · [**Lean 4 code**](./lean) · [Formalization status](#lean-4-formalization) · [Main statements](#main-statements) · [Credits](#sources-and-contributions)

**Status.** The manuscript presents a candidate proof under $(H_K)$. Lean verifies the reduction from ordinary Chowla correlations to uniform Sarnak disjointness over every number field. The arithmetic proof from $(H_K)$ remains incomplete in Lean.

Can a dynamical system of zero entropy correlate with the Möbius function on the Gaussian integers?

Let $S$ and $T$ be commuting homeomorphisms of a compact metric space $M$. Suppose their joint $\mathbb Z^2$-action has zero topological entropy. For every continuous $F \colon M \to \mathbb C$, the predicted cancellation is

$$
\lim_{N\to\infty}\sup_{y\in M}
\left|
\frac{1}{(2N+1)^2}
\sum_{|m|,|n|\le N}
\mu_{\mathbb Q(i)}(m+in)\,F(S^mT^n y)
\right|=0.
$$

The entropy condition applies to the whole plane. A single row can still carry an arbitrary binary sequence. The supremum allows the starting point to change with $N$.

## Main statements

The manuscript *Ordinary Chowla Correlations and Möbius Disjointness over Number Fields* proposes the following two results for every fixed number field $K$. Both use the zero-free estimate below.

- **Möbius disjointness (Theorem 1.1).** The uniform cancellation above extends to continuous zero-entropy actions of the additive group of $\mathcal O_K$ and to either the Möbius or the Liouville function of the principal ideal $(n)$. The averaging regions are dilates of a fixed bounded Jordan measurable set. In the Gaussian case this includes squares and discs.
- **Ordinary Chowla correlations (Theorem 1.2).** Fix $k\ge 1$ nonconstant affine forms $a_j n+b_j$ over $\mathcal O_K$ with pairwise distinct roots. Choose $w_j$ to be Möbius or Liouville independently for each form. The proposed result is that the ordinary average of $\prod_{j=1}^k w_j(a_j n+b_j)$ tends to zero, even with a fixed weight factoring through a finite additive quotient.

**Analytic input.** For every unitary Hecke character $\chi$ of $K$, including those of infinite order, $L(s,\chi)$ has no zeros in $\operatorname{Re}(s)>7/8$. The manuscript retains this as hypothesis $(H_K)$, citing [Boyang Hu, Theorem 1.2](https://hexagonmath.org/2610.00216v2). The [Lean formalization of this input](https://github.com/Rogerhu12/hecke-seven-eighths) is a separate project.

## Lean 4 formalization

The [Lean project](./lean) is in the `lean/` directory. The [proof guide and build instructions](./lean/README.md) describe each step and its hypotheses.

### What Lean verifies

Fix a number field $K$ and use an integral basis to identify $\mathcal O_K$ with $\mathbb Z^{[K:\mathbb Q]}$. On each bounded Jordan measurable region $\Omega$, the full mixed affine cancellation in Theorem 1.2 is equivalent to the following condition on the Liouville function alone. For every nonempty finite set $S \subset \mathcal O_K$ of even cardinality,

$$
\lim_{R\to\infty} \frac{1}{R^{[K:\mathbb Q]}}
\sum_{n\in R\Omega\cap\mathcal O_K}
\prod_{h\in S}\lambda_K(n+h)=0.
$$

Here $\lambda_K(n)$ is the Liouville function of the principal ideal $(n)$, extended by zero at the origin. This criterion uses only unweighted, distinct shifts. The proof uses correlations of order $2k$ to remove a periodic weight from a product of $k$ shifts.

| Verified result | Lean declaration |
| --- | --- |
| Equivalence on one region | [`affine_iff_even_liouville`](./lean/SarnakK/Core.lean) |
| Theorem 1.2 implies Theorem 1.1 | [`theorem11_of_theorem12`](./lean/SarnakK/Field.lean) |
| Ordinary correlations imply iterated local Gowers uniformity | [`localUniformity_of_ordinaryChowla`](./lean/SarnakK/Converse.lean) |
| Quantitative prime replacement bound on lattice boxes | [`box_prime_model_bound`](./lean/SarnakK/BoxReplacement.lean) |
| One good fixed side at each tolerance gives joint decay for all growing lengths | [`FixedSide.joint`](./lean/SarnakK/JointLengths.lean) |
| Exact CRT and common prediction bound on prime ideal rows | [`dyadic_observation`](./lean/SarnakK/OrdinaryObservation.lean) |
| Removal of prime marks for time-dependent complex tests | [`ideal_erase_time`](./lean/SarnakK/IdealEraseTime.lean) |
| Recovery for one signed affine form with extra squarefree conditions | [`single_affine_of_local`](./lean/SarnakK/SingleRecovery.lean) |
| Weighted change of length from two-band upper estimates | [`WeightedDescent.tendsto_zero`](./lean/SarnakK/WeightedDescent.lean) |
| Prime replacement for arbitrary amplitudes dominated by the principal von Mangoldt weight | [`prime_lattice_majorant`](./lean/SarnakK/LatticeMajorant.lean) |
| Marked product cancellation under the finite dictionary and linear forms hypotheses | [`PrimeRecord.cancellation`](./lean/SarnakK/PrimeRecord.lean) |

### Porting the ordinary Chowla proof

The [source map](./lean/README.md#porting-the-ordinary-chowla-argument) links the relevant theorems in Vojdanovski's formalization to their number-field counterparts and the missing steps.

[WindowRecovery](./lean/SarnakK/WindowRecovery.lean) gives a second all-orders reduction. The ordinary law can keep its time and auxiliary randomness alongside the uniform residue. [SamplePath](./lean/SarnakK/SamplePath.lean) selects one path with simultaneous control of countably many losses. [ExteriorLimit](./lean/SarnakK/ExteriorLimit.lean) proves the weighted product identity from conditional expectations and exterior approximation. The short-box step can be tested on [separated centres](./lean/SarnakK/SeparatedTests.lean).

### Hecke characters and prime sums

The [analytic proof guide](./lean/README.md#hecke-hypothesis) follows the
Dirichlet series, Mellin inversion, contour shift and removal of higher
prime powers. The [class group calculation](./lean/README.md#class-twists-and-prime-generators)
constructs the finite divisor map on idèle classes and projects onto
a specified ideal class. For a smooth weight supported inside the
positive axis, [smooth_count_class](./lean/SarnakK/ClassPrimeEstimate.lean)
has main term $X\mathcal M f(1)/h_K$ for the sum weighted by
$\log N\mathfrak p$. This theorem uses the norm-character alternative and
a disk growth bound in addition to $(H_K)$.

The [generator estimate](./lean/SarnakK/UnitMain.lean) groups associates
by their ideal, with a separate contribution from the constant mode.
The proof takes the unit-group Fourier expansion and a summable error
bound as inputs. For nontrivial residue characters,
[ray_estimate](./lean/SarnakK/RayEstimate.lean) constructs the Hecke
extensions with the required principal coefficients from compatible
finite and angular data. [smooth_residue](./lean/SarnakK/SmoothResidue.lean)
derives the expansion for compactly supported weights by Fourier inversion
on the norm-one group modulo the integral units. It still requires
quantitative growth and Fourier bounds.
The [profile estimate](./lean/SarnakK/ProfileEstimate.lean) replaces the
Fourier bounds by translation estimates on the periodized weight and its
fourth radial derivative. The [untwisted estimate](./lean/SarnakK/UntwistedMain.lean)
retains the Mellin mass of its constant mode. With fixed profile and
growth constants and $BT_0 \le X^m$ for fixed $m$,
[mode_saving](./lean/SarnakK/ModeSaving.lean) bounds the error budget
after multiplying by $\log(X)/X$ by $O(X^{-1/10})$.

For a fixed smooth compactly supported weight away from norm zero,
[fixed_residue and fixed_untwisted](./lean/SarnakK/FixedPrime.lean) prove
this rate from the Hecke hypothesis, the norm-character alternative and
a disk growth bound. The translation and radial bounds are proved for
the weight. Their constants may depend on the weight and character.

[The angular estimate](./lean/SarnakK/UniformAngular.lean) is uniform
in a nontrivial residue character and the angular frequency under
explicit modulus and growth restrictions. [Prime exchanges](./lean/SarnakK/PrimeExchanges.lean)
uses positivity of the untwisted main term to choose prime generators
with distinct ideals near the identity. The [short-box argument](./lean/SarnakK/SmallMarkTransfer.lean)
selects a group of prime marks after proving the two mean-square bounds
under norm, mass and distinctness conditions.
[Dyadic lowering](./lean/SarnakK/PrimeBias.lean) uses the prime generators
above to transfer a positive density of separated correlations to a
single smaller scale. [The needed upper estimate](./lean/SarnakK/LoweredDecay.lean)
for the lowered correlations remains open.
[The window construction](./lean/SarnakK/WindowConstruction.lean) propagates
an exterior approximation at the origin in a stationary law.
[CompactLimit](./lean/SarnakK/CompactLimit.lean) constructs a stationary
weak limit on a fixed region and identifies its finite sign moments.
[SampledRows](./lean/SarnakK/EmpiricalRecovery.lean) describes the remaining
exterior approximation and comparison to sampled prime rows in this model.
[PredictionLaw](./lean/SarnakK/PredictionLaw.lean) keeps the time coordinate
and proves the translation and dilation laws for conditional means.
[TimedRecovery](./lean/SarnakK/TimedRecovery.lean) gives the corresponding
reduction using the predicted product.
[PrimeRecovery](./lean/SarnakK/PrimeRecovery.lean) proves exterior
approximation on this time-resolved model from the prime supply.
It uses two primes chosen after the observation sites have been fixed.
The small common dictionary and the comparison with the prime rows
still have to be constructed.

The [open obligations](./lean/README.md#open-obligations)
explain where these estimates fit in the arithmetic argument.

### What remains open in Lean

The [deterministic reduction](./lean/SarnakK/RecordRecovery.lean) takes two inputs.

1. Deduce `FixedSide` from $(H_K)$. For each order, annulus and tolerance, find one fixed positive integer side with small average local Gowers norm at every sufficiently large real cutoff.
2. Prove `RecordRealization`. This requires constructing the exterior predictions and a common small dictionary in the ordinary limit law, establishing the upper estimates for the two prime bands and approximating the ordinary moment by the resulting marked product.

The window version requires arithmetic sparsity for the pulled-back tests and a construction of the window law, prime rows and simultaneous estimates in addition to the cited inputs. The [proof map](./lean/README.md#open-obligations) distinguishes these internal constructions from the cited results on linear forms, prime elements and inverse detection. The code states the required inputs explicitly. The [new prime estimate](./lean/SarnakK/PrimeMajorant.lean) uses word order at least the number of shifts. Cauchy–Schwarz with the positive prime majorant removes the amplitude before replacement.

[GitHub Actions](https://github.com/hxypqr/sarnak-number-fields/actions/workflows/lean.yml) builds the Lean 4.35.0 library and runs [the dependency audit](./lean/Audit.lean). The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The hypotheses in each theorem statement must also be checked.

## Sources and contributions

[Wenbo Sun](https://arxiv.org/abs/1902.09712v2) formulated a broader question for multiplicative functions over number fields. This project focuses on Möbius and Liouville weights and adapts [Vlado Vojdanovski’s work on ordinary Chowla correlations](https://github.com/Vlado-V/ordinary-chowla). For the classical integer case, see [Norm90732’s Sarnak project](https://github.com/Norm90732/sarnak-lean).

Xiyu Hu proposed the number-field problem and suggested connections with short integer relations, arithmetic tensor geometry and Kakeya sets. ChatGPT developed the proposed extension of Vojdanovski’s argument, carried out the derivations and drafted the manuscript.

Codex developed the Lean formalization in this repository. The full number-field argument still awaits independent human review.
