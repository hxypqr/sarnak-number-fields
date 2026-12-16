# Sarnak’s conjecture over number fields

[**Manuscript (PDF)**](Sarnak_Number_Fields_AMS.pdf) · [TeX source](Sarnak_Number_Fields_AMS.tex) · [**Lean 4 code**](./lean) · [External inputs](#external-inputs) · [Main statements](#main-statements) · [Proof status](#lean-4-formalization) · [Build and audit](#build-and-audit) · [Credits](#sources-and-contributions)

**The internal argument has been fully formalized in Lean 4.** It is self-contained given the [Hecke hypothesis](#hecke-hypothesis) and [two estimates from the literature](#two-estimates-from-the-literature). From these inputs, the [joint theorem](./extensions/analytic-bridge/Detected.lean#L35-L38) derives ordinary affine Chowla correlations and uniform Möbius disjointness over every number field. The [joint local audit](#build-and-audit) checked **12,181 distinct declarations**.

**Author’s note.** I have not yet had time to check whether the Lean statement of each major intermediate result matches the intended mathematical claim.

## External inputs

In the 16 December 2026 code, the Hecke hypothesis appears in both [theorem statements](./lean/SarnakK/Field.lean#L84-L90). For the two additional estimates, we state the precise hypotheses in Lean and cite the original papers. We have not formalized the proofs of these two estimates in this version.

### Hecke hypothesis

**Boyang Hu, [*A seven-eighths zero-free half-plane for unitary Weil L-functions*, Theorem 1.2](https://hexagonmath.org/2610.00216v2).** For every unitary Hecke character $\chi$ of $K$, including those of infinite order, $L(s,\chi)$ has no zeros in $\mathrm{Re}(s)>7/8$. Our [hypothesis $(H_K)$](./lean/SarnakK/Hecke.lean#L53) also specifies the analytic continuation and the possible simple pole on $\mathrm{Re}(s)=1$.

Hu’s [Lean project](https://github.com/Rogerhu12/hecke-seven-eighths) proves [`heckeL_zeroFree`](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/Solution/HeckeSevenEighthsSolution.lean#L53-L85). Our [analytic extension](./extensions/analytic-bridge/README.md) uses the upstream work on functional equations. The zero-free theorem itself remains an explicit hypothesis here.

### Two estimates from the literature

**1. The quantitative Gowers inverse theorem on integer intervals.** We use [Theorem 1.2](https://arxiv.org/pdf/2402.17994v3#page=1) of James Leng, Ashwin Sah and Mehtaab Sawhney, *Quasipolynomial bounds on the inverse theorem for the Gowers $U^{s+1}[N]$-norm*. This quantitative version of the [Green–Tao–Ziegler theorem](https://arxiv.org/abs/1009.3998) gives a correlation between a 1-bounded function with large Gowers norm and a nilsequence of controlled complexity. We prove in Lean that our [coordinate formulation](./lean/SarnakK/PlaneKLieInverseTheorem.lean#L60) yields the common family of models required by [`InverseModels`](./lean/SarnakK/TowerKModels.lean#L27-L32).

Related Lean proofs include [OpenAI’s interval inverse theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions/Lattices/NativeIntegerIntervalInverse.lean#L15) and Vlado Vojdanovski’s [interval formulation](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Direct/Inverse.lean#L24) and [common family of models](https://github.com/Vlado-V/ordinary-chowla/blob/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/Direct/Models.lean#L38). These proofs use different definitions and are not imported here.

**2. Gowers uniformity of the prime weight over a number field.** We use the full-box case of [Corollary 9.2](https://arxiv.org/pdf/2306.16983v5#page=37) in Wataru Kai’s *Linear patterns of prime elements in number fields*, also stated as [Theorem 2.2](https://arxiv.org/pdf/2306.16983v5#page=7). For each fixed Gowers order, the norm of the difference between the von Mangoldt weight and its Cramér model decays faster than any fixed inverse power of the logarithm of the box size.

Our input [`Kai.OneBox K`](./lean/SarnakK/MixedKKaiOne.lean#L56-L58) asks for this [full-box estimate](./lean/SarnakK/MixedKKaiCorollary.lean#L26-L29) in just one integral basis. From this input, we [derive the required estimates in every integral basis](./lean/SarnakK/MixedKKaiOne.lean#L60-L62) in Lean.

## The Gaussian integers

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

The manuscript *Ordinary Chowla Correlations and Möbius Disjointness over Number Fields* proposes the following two results for every fixed number field $K$. Both assume the [Hecke hypothesis](#hecke-hypothesis) above.

- **Möbius disjointness (Theorem 1.1).** The uniform cancellation above extends to continuous zero-entropy actions of the additive group of $\mathcal O_K$ and to either the Möbius or the Liouville function of the principal ideal $(n)$. The averaging regions are dilates of a fixed bounded Jordan measurable set. In the Gaussian case this includes squares and discs.
- **Ordinary Chowla correlations (Theorem 1.2).** Fix $k\ge 1$ nonconstant affine forms $a_j n+b_j$ over $\mathcal O_K$ with pairwise distinct roots. Choose $w_j$ to be Möbius or Liouville independently for each form. The proposed result is that the ordinary average of $\prod_{j=1}^k w_j(a_j n+b_j)$ tends to zero, even with a fixed weight factoring through a finite additive quotient.

## Lean 4 formalization

[**Joint theorem**](./extensions/analytic-bridge/Detected.lean) · [Core proof](./lean/SarnakK/TowerKDetected.lean) · [Proof guide](./lean/README.md) · [Analytic extension](./extensions/README.md) · [Verification runs](https://github.com/hxypqr/sarnak-number-fields/actions/workflows/lean.yml)

### What the joint theorem proves

For a number field $K$, [`ordinary_and_uniform_of_two_estimates`](./extensions/analytic-bridge/Detected.lean) takes `InverseModels`, `Kai.OneBox K` and `Hecke.Hypothesis K`. It returns ordinary Chowla and uniform Sarnak for **every** choice of integral coordinates. In particular, it suffices to control the prime weight in one basis.

The companion theorem [`both_of_two_estimates`](./extensions/analytic-bridge/Detected.lean#L22-L25) allows the prime estimate itself to depend on $(H_K)$. Its conclusion is `Theorem12 K ∧ Theorem11 K`. Both [statements](./lean/SarnakK/Field.lean) include $(H_K)$ as an antecedent.

### What remains open in Lean

Lean checks every step from the stated inputs to the two conclusions. This version leaves the correspondence between the [two cited estimates](#two-estimates-from-the-literature) and their precise Lean formulations to mathematical review. The deduction from $(H_K)$ alone is outside the scope of this check.

### What changed in the proof

The earlier [five-input reduction](./lean/SarnakK/TowerInternal.lean) used a central factorization estimate. [DetectKDetection.lean](./lean/SarnakK/DetectKDetection.lean) now proves horizontal detection, central factorization for the required polynomial spaces and graph detection at every degree. [`unconditional_windows`](./lean/SarnakK/TowerKDetected.lean) proves the window comparison without an arithmetic assumption.

The [analytic extension](./extensions/analytic-bridge/README.md) supplies both completed functional equations. [AllFields.lean](./extensions/analytic-bridge/AllFields.lean) handles the Dedekind zeta function and [NonNorm.lean](./extensions/analytic-bridge/NonNorm.lean) handles the remaining Hecke characters. The [bridge audit](./extensions/analytic-bridge/verification/Audit.log) includes the joint theorem.

The extension includes the relevant files from [Rogerhu12/hecke-seven-eighths at `c77efa9`](https://github.com/Rogerhu12/hecke-seven-eighths/tree/c77efa9237c4635ed61933fbca98722c359c984a), the [357-module manifest](./extensions/non-norm/sources.json), the [upstream license](./extensions/non-norm/upstream/LICENSE) and the [FLT attribution](./extensions/non-norm/upstream/vendor/flt/ATTRIBUTION.md). The Hecke zero-free theorem is outside this import graph.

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

The [GitHub workflow](./.github/workflows/lean.yml) builds the core on Linux. The local check also loaded the analytic extension. The counts below refer to the 16 December 2026 snapshot.

| Audit scope | Distinct declarations |
| --- | ---: |
| [Core](./lean/Audit.lean) | 12,157 |
| Core and all three extension lists, after removing duplicates | **12,181** |

The axiom check allows only `propext`, `Classical.choice` and `Quot.sound`. It verifies deductions under the hypotheses in each theorem’s type. Those hypotheses still need proofs or separate justification.

With elan, Git and Python 3 installed, run these commands from the repository root to check the core.

```sh
cd lean
lake exe cache get
lake build
python3 audit.py
```

To check the joint theorem with Lean 4.35.0, return to the repository root and run the following in PowerShell 7. The script uses the pinned sources included here. The [extension guide](./extensions/README.md) also gives the two standalone checks.

```powershell
./extensions/analytic-bridge/check.ps1 -Source ./extensions/non-norm/upstream
```

## Sources and contributions

[Wenbo Sun](https://arxiv.org/abs/1902.09712v2) formulated a broader question for multiplicative functions over number fields. This project focuses on Möbius and Liouville weights and adapts the argument in Vlado Vojdanovski’s [*Ordinary Chowla correlations of all orders*](https://hexagonmath.org/2612.02033v2) ([Lean project](https://github.com/Vlado-V/ordinary-chowla)). For the classical integer case, see [Norm90732’s Sarnak project](https://github.com/Norm90732/sarnak-lean).

Xiyu Hu proposed the number-field problem and suggested connections with short integer relations, arithmetic tensor geometry and Kakeya sets. ChatGPT developed the proposed extension of Vojdanovski’s argument, carried out the derivations and drafted the manuscript.

Codex developed the Lean formalization in this repository. The full number-field argument still awaits independent human review.
