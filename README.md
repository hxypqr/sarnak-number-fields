# Sarnak’s conjecture over number fields

[**Manuscript (PDF)**](Sarnak_Number_Fields_AMS.pdf) · [TeX source](Sarnak_Number_Fields_AMS.tex) · [**Lean 4 code**](https://github.com/hxypqr/sarnak-number-fields/tree/lean-sarnak-k/lean) · [Formalization status](#lean-4-formalization) · [Main statements](#main-statements) · [Credits](#sources-and-contributions)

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

The [Lean project](https://github.com/hxypqr/sarnak-number-fields/tree/lean-sarnak-k/lean) lives on the `lean-sarnak-k` branch. The [proof guide and build instructions](https://github.com/hxypqr/sarnak-number-fields/blob/lean-sarnak-k/lean/README.md) describe each step and its hypotheses.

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
| Equivalence on one region | [`affine_iff_even_liouville`](https://github.com/hxypqr/sarnak-number-fields/blob/1ffbe65ba95801c79eab47de239aa0dd43a7fc1f/lean/SarnakK/Core.lean) |
| Theorem 1.2 implies Theorem 1.1 | [`theorem11_of_theorem12`](https://github.com/hxypqr/sarnak-number-fields/blob/1ffbe65ba95801c79eab47de239aa0dd43a7fc1f/lean/SarnakK/Field.lean) |
| Ordinary correlations imply iterated local Gowers uniformity | [`localUniformity_of_ordinaryChowla`](https://github.com/hxypqr/sarnak-number-fields/blob/1ffbe65ba95801c79eab47de239aa0dd43a7fc1f/lean/SarnakK/Converse.lean) |
| Quantitative prime replacement bound on lattice boxes | [`box_prime_model_bound`](https://github.com/hxypqr/sarnak-number-fields/blob/1ffbe65ba95801c79eab47de239aa0dd43a7fc1f/lean/SarnakK/BoxReplacement.lean) |

### What remains open in Lean

The [arithmetic reduction](https://github.com/hxypqr/sarnak-number-fields/blob/1ffbe65ba95801c79eab47de239aa0dd43a7fc1f/lean/SarnakK/ArithmeticMain.lean) still requires two estimates.

1. Deduce short-box Gowers cancellation from $(H_K)$ as the side length $h$ and ambient scale $X$ grow together with $\log h/\log X\to 0$.
2. Starting from the iterated local estimate at order $r\ge 2$, recover ordinary correlations of up to $r+1$ distinct Liouville shifts with a periodic weight. The verified converse starts from ordinary correlations of all orders.

[GitHub Actions verified commit `1ffbe65b`](https://github.com/hxypqr/sarnak-number-fields/actions/runs/49512514137) with Lean 4.35.0. The build covers 44 modules. The [axiom audit](https://github.com/hxypqr/sarnak-number-fields/blob/1ffbe65ba95801c79eab47de239aa0dd43a7fc1f/lean/Audit.lean) checked 93 declarations and found only `propext`, `Classical.choice` and `Quot.sound`. The two remaining estimates are explicit hypotheses in the reduction.

## Sources and contributions

[Wenbo Sun](https://arxiv.org/abs/1902.09712v2) formulated a broader question for multiplicative functions over number fields. This project focuses on Möbius and Liouville weights and adapts [Vlado Vojdanovski’s work on ordinary Chowla correlations](https://github.com/Vlado-V/ordinary-chowla). For the classical integer case, see [Norm90732’s Sarnak project](https://github.com/Norm90732/sarnak-lean).

Xiyu Hu proposed the number-field problem and suggested connections with short integer relations, arithmetic tensor geometry and Kakeya sets. ChatGPT developed the proposed extension of Vojdanovski’s argument, carried out the derivations and drafted the manuscript.

Codex developed the Lean formalization in this repository. The full number-field argument still awaits independent human review.
