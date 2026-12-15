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

## Remaining arithmetic obligations

[Reduction](SarnakK/Reduction.lean) states two explicit inputs. The theorem
`theorem11_of_inputs` takes both as arguments. Neither is declared as an axiom.

| Input | What remains to be proved |
| --- | --- |
| `ShortBoxTarget K` | From the Hecke input, prove decay of the short-box Gowers averages in archimedean annuli for every fixed order. This includes the manuscript's lifting, rigidity, approximation and change of scale arguments. |
| `RecoveryTarget K` | Recover ordinary affine cancellation with periodic multipliers and both weights from the local limit at order $r$ for at most $r+1$ forms. This includes recovery of the ordinary law, prime replacement and squarefree tails. |

[Hecke](SarnakK/Hecke.lean) specifies the analytic input via the idèle
class group, local values, the ideal Dirichlet series, continuation and
nonvanishing. The external Hecke proof is not imported. Proving that input
alone would leave the two obligations above.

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
* This Lean extension was developed with Codex. The [Apache-2.0 license](LICENSE)
  in this directory covers the code here.
