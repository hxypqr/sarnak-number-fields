# Sarnak’s conjecture over number fields

[**Manuscript (PDF)**](Sarnak_Number_Fields_AMS.pdf) · [TeX source](Sarnak_Number_Fields_AMS.tex) · [**Lean 4 code**](./lean) · [Proof status](#lean-4-formalization) · [Build and audit](#build-and-audit) · [Main statements](#main-statements) · [Credits](#sources-and-contributions)

**Conditional Lean proof · 16 December 2026.** The [joint theorem](./extensions/analytic-bridge/Detected.lean) derives ordinary affine Chowla and uniform Sarnak disjointness over every number field from the Hecke zero-free hypothesis $(H_K)$ and [two additional inputs](#what-remains-open-in-lean). A joint local audit checked **12,181 distinct declarations**.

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

[**Joint theorem**](./extensions/analytic-bridge/Detected.lean) · [Core proof](./lean/SarnakK/TowerKDetected.lean) · [Proof guide](./lean/README.md) · [Analytic extension](./extensions/README.md) · [Verification runs](https://github.com/hxypqr/sarnak-number-fields/actions/workflows/lean.yml)

### What the joint theorem proves

For a number field $K$, [`ordinary_and_uniform_of_two_estimates`](./extensions/analytic-bridge/Detected.lean) takes `InverseModels`, `Kai.OneBox K` and `Hecke.Hypothesis K`. It returns ordinary Chowla and uniform Sarnak for **every** choice of integral coordinates. In particular, it suffices to control the prime weight in one basis.

The companion theorem `both_of_two_estimates` allows the prime estimate itself to depend on $(H_K)$. Its conclusion is `Theorem12 K ∧ Theorem11 K`. Both [statements](./lean/SarnakK/Field.lean) include $(H_K)$ as an antecedent.

### What remains open in Lean

The two additional inputs are explicit theorem parameters. The derivation from $(H_K)$ alone remains open in this project.

| Input | What the proof needs |
| --- | --- |
| [`InverseModels`](./lean/SarnakK/TowerKModels.lean) | A quantitative interval inverse theorem with a common family of models and bounds on size and order. |
| [`Kai.OneBox K`](./lean/SarnakK/MixedKKaiOne.lean) | In one integral basis, a [Gowers uniformity estimate](./lean/SarnakK/MixedKKaiCorollary.lean) on full boxes for the difference between the principal von Mangoldt weight and its Cramér model. |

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

[Wenbo Sun](https://arxiv.org/abs/1902.09712v2) formulated a broader question for multiplicative functions over number fields. This project focuses on Möbius and Liouville weights and adapts [Vlado Vojdanovski’s work on ordinary Chowla correlations](https://github.com/Vlado-V/ordinary-chowla). For the classical integer case, see [Norm90732’s Sarnak project](https://github.com/Norm90732/sarnak-lean).

Xiyu Hu proposed the number-field problem and suggested connections with short integer relations, arithmetic tensor geometry and Kakeya sets. ChatGPT developed the proposed extension of Vojdanovski’s argument, carried out the derivations and drafted the manuscript.

Codex developed the Lean formalization in this repository. The full number-field argument still awaits independent human review.
