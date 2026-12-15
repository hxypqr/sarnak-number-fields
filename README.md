# Sarnak’s conjecture over number fields

[**Manuscript (PDF)**](Sarnak_Number_Fields_AMS.pdf) · [Main statements](#main-statements) · [Sources and contributions](#sources-and-contributions)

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

## Sources and contributions

[Wenbo Sun](https://arxiv.org/abs/1902.09712v2) formulated a broader question for multiplicative functions over number fields. This project focuses on Möbius and Liouville weights and adapts [Vlado Vojdanovski’s work on ordinary Chowla correlations](https://github.com/Vlado-V/ordinary-chowla). For the classical integer case, see [Norm90732’s Sarnak project](https://github.com/Norm90732/sarnak-lean).

Xiyu Hu proposed the number-field problem and suggested connections with short integer relations, arithmetic tensor geometry and Kakeya sets. ChatGPT developed the proposed extension of Vojdanovski’s argument, carried out the derivations and drafted the manuscript.

**Review status.** The number-field argument is a candidate proof. It has not undergone independent human review or formal verification.
