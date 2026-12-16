# Sarnak’s conjecture over number fields

[**Manuscript (PDF)**](Sarnak_Number_Fields_AMS.pdf) · [TeX source](Sarnak_Number_Fields_AMS.tex) · [**Lean 4 code**](./lean) · [Proof status](#lean-4-formalization) · [Build and audit](#build-and-audit) · [Main statements](#main-statements) · [Credits](#sources-and-contributions)

**Both manuscript conclusions now have conditional Lean proofs.** For every number field, [`both_of_sources`](./lean/SarnakK/TowerInternal.lean) derives Theorems 1.2 and 1.1 from five explicit inputs. The [analytic extension](./extensions/README.md) supplies two of them. Three additional inputs remain alongside the Hecke zero-free hypothesis $(H_K)$. The proof from $(H_K)$ alone remains incomplete.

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

**Analytic input.** For every unitary Hecke character $\chi$ of $K$, including those of infinite order, $L(s,\chi)$ has no zeros in $\operatorname{Re}(s)>7/8$. The manuscript takes this as [hypothesis $(H_K)$](./lean/SarnakK/Hecke.lean), citing [Boyang Hu, Theorem 1.2](https://hexagonmath.org/2610.00216v2). The [Lean formalization of this input](https://github.com/Rogerhu12/hecke-seven-eighths) is a separate project.

## Lean 4 formalization

[**Core build · 16 December 2026**](https://github.com/hxypqr/sarnak-number-fields/actions/runs/49832419761) · [Source at `404f840`](https://github.com/hxypqr/sarnak-number-fields/tree/404f84076f60fcb2671b1be4764717ca67528371/lean) · [Detailed proof guide](./lean/README.md) · [Analytic extension](./extensions/README.md)

### What the joint theorem proves

[Field.lean](./lean/SarnakK/Field.lean) defines the two manuscript statements. For a fixed number field $K$, Theorem 1.2 asserts that $(H_K)$ implies ordinary affine Chowla in every integral coordinate system. Theorem 1.1 asserts that $(H_K)$ implies uniform Sarnak disjointness in every such system.

The proof in [TowerInternal.lean](./lean/SarnakK/TowerInternal.lean) supplies the graph and window comparison step. It handles the commutative case by a [multivariable Weyl estimate](./lean/SarnakK/PlaneKWCube.lean) and the noncommutative case by [successive lifts](./lean/SarnakK/RowsKFixed.lean) and a [central obstruction](./lean/SarnakK/KaiKBoxReduction.lean). The five inputs to `both_of_sources` are listed below.

| Input | Role |
| --- | --- |
| [`FilteredInverse`](./lean/SarnakK/RealizeKFiltered.lean) | A quantitative interval inverse theorem at arbitrarily large Gowers orders |
| [`Kai.Simultaneous`](./lean/SarnakK/KaiKSimultaneous.lean) | Simultaneous prime correlations in a fixed integral basis |
| [`MalcevCentralEstimate`](./lean/SarnakK/DetectKMalcev.lean) | Quantitative central factorization on cubes for all coordinates and orders |
| [`NonNormCompletedEquation`](./lean/SarnakK/AnalyticKSource.lean) | The completed Hecke functional equation outside the norm family |
| [`DedekindEquation`](./lean/SarnakK/AnalyticKZeta.lean) | The completed Dedekind zeta equation |

The companion theorem [`chowla_sarnak_of_sources`](./lean/SarnakK/TowerInternal.lean) takes the five inputs and [`ZeroFreeGerms K`](./lean/SarnakK/KaiKZeroFree.lean) and returns both conclusions directly. The latter condition expresses nonvanishing in terms of analytic continuation of the Dirichlet series.

### What the analytic extension proves

The [analytic extension](./extensions/README.md) proves both functional equations from pinned sources. Its [`chowla_sarnak_of_arithmetic_sources`](./extensions/non-norm/NonNorm.lean) gives the two conclusions for every integral coordinate system from the first three inputs and `ZeroFreeGerms K`. The extension has [its own build instructions](./extensions/non-norm/README.md) and [audit report](./extensions/non-norm/verification.log).

The extension includes the relevant files from [Rogerhu12/hecke-seven-eighths at `c77efa9`](https://github.com/Rogerhu12/hecke-seven-eighths/tree/c77efa9237c4635ed61933fbca98722c359c984a), the [357-module manifest](./extensions/non-norm/sources.json), the [upstream license](./extensions/non-norm/upstream/LICENSE) and the [FLT attribution](./extensions/non-norm/upstream/vendor/flt/ATTRIBUTION.md). The Hecke zero-free theorem is outside this import graph.

### What remains open in Lean

An alternative route, [`both_of_models_lines`](./lean/SarnakK/TowerKModels.lean), uses a common family of inverse models and the two functional equations. Under $(H_K)$ it asks for **one** integral coordinate system in which both a [Cramér model estimate](./lean/SarnakK/MixedKKaiCorollary.lean) and a [one-parameter estimate](./lean/SarnakK/DetectKLineTest.lean) at every order $s^2$ for $s\ge 2$ hold. It then gives the conclusions for **every** coordinate system. The [proof guide](./lean/README.md#current-proof-status) distinguishes these two routes and their assumptions.

### What Lean verifies

The key simplification is that **even correlations of a single weight suffice**. Fix integral coordinates on $\mathcal O_K$ and a bounded Jordan measurable region $\Omega$. On this same region, the full mixed affine cancellation of Theorem 1.2 is equivalent to the following assertion. For every nonempty finite set $S \subset \mathcal O_K$ of even cardinality,

$$
\lim_{R\to\infty} \frac{1}{R^{[K:\mathbb Q]}}
\sum_{n\in R\Omega\cap\mathcal O_K}
\prod_{h\in S}\lambda_K(n+h)=0.
$$

Here $\lambda_K(n)$ is the Liouville function of the principal ideal $(n)$, extended by zero at the origin. This criterion uses only unweighted, distinct shifts. The proof uses correlations of order $2k$ to remove a periodic weight from a product of $k$ shifts.

| Verified step | Lean declaration |
| --- | --- |
| Even Liouville shifts are equivalent to mixed affine cancellation on a fixed region | [`affine_iff_even_liouville`](./lean/SarnakK/Core.lean) |
| The equivalence holds for all regions in fixed coordinates | [`ordinary_iff_even`](./lean/SarnakK/Core.lean) |
| Ordinary Chowla implies uniform Sarnak in those coordinates | [`chowla_implies_sarnak`](./lean/SarnakK/Field.lean) |
| Theorem 1.2 implies Theorem 1.1 for each number field | [`theorem11_of_theorem12`](./lean/SarnakK/Field.lean) |

See the [porting guide](./lean/README.md#porting-the-ordinary-chowla-argument) for the correspondence with Vojdanovski’s integer argument and the [analytic guide](./lean/README.md#hecke-hypothesis) for the prime sums.

### Build and audit

**11,555 distinct declarations passed a joint local axiom check** on 16 December 2026. The two extension reports list 5 and 12 declarations, with one in common. Together they add 16 to the core count.

The local Lean 4.35.0 audit for [`404f840`](https://github.com/hxypqr/sarnak-number-fields/commit/404f84076f60fcb2671b1be4764717ca67528371) passed for **11,539 distinct declarations**. The [GitHub Actions run](https://github.com/hxypqr/sarnak-number-fields/actions/runs/49832419761) checks the same core library on Linux. To reproduce the checks from the repository root with elan, Git and Python 3 installed, run

```sh
cd lean
lake exe cache get
lake build
python3 audit.py
```

The [audit script](./lean/audit.py) checks every declaration in [Audit.lean](./lean/Audit.lean) against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. Explicit mathematical hypotheses are part of each theorem’s type. They remain obligations even when the audit passes.

To check the analytic extension after building the core, run the following from the repository root in PowerShell 7 with Lean 4.35.0 on the path. The second script also compiles the Dedekind modules required by the Hecke argument.

```powershell
./extensions/all-fields/check.ps1
./extensions/non-norm/check.ps1
```

## Sources and contributions

[Wenbo Sun](https://arxiv.org/abs/1902.09712v2) formulated a broader question for multiplicative functions over number fields. This project focuses on Möbius and Liouville weights and adapts [Vlado Vojdanovski’s work on ordinary Chowla correlations](https://github.com/Vlado-V/ordinary-chowla). For the classical integer case, see [Norm90732’s Sarnak project](https://github.com/Norm90732/sarnak-lean).

Xiyu Hu proposed the number-field problem and suggested connections with short integer relations, arithmetic tensor geometry and Kakeya sets. ChatGPT developed the proposed extension of Vojdanovski’s argument, carried out the derivations and drafted the manuscript.

Codex developed the Lean formalization in this repository. The full number-field argument still awaits independent human review.
