# Localization of integral Gowers cubes

The Lean statement [FixedSide.joint](SarnakK/JointLengths.lean) is a length transfer. Its hypothesis concerns the principal-ideal Liouville function in a fixed integral basis of an arbitrary number field. The deterministic part works with any real one-bounded word. It does not use prime distribution or an inverse theorem.

## Quantifiers

Write $D=[K:\mathbb Q]$, $Q_h=[0,h)^D\cap\mathbb Z^D$ in integral coordinates, and $A_L(X)$ for the set of $n$ with $X/L\le|\sigma n|\le LX$ at every embedding. For a fixed $s\ge2$ put

$$
U(h,X,L)=X^{-D}\sum_{n\in A_L(X)}
   \|\lambda_K(n+\cdot)\|_{U^s(Q_h)}.
$$

The norm to the power $2^s$ is the mean over *all* cubes with vertices in the box. The denominator includes degenerate cubes. The following input suffices.

> For every $L>1$ and $\epsilon>0$ there is an integer $h>0$ such that $U(h,X,L)<\epsilon$ for all sufficiently large real $X$.

Then for every $L>1$ and $\epsilon>0$ there are $H_0,X_0$ such that $U(H,X,L)<\epsilon$ for every $H\ge H_0$ and $X\ge X_0$. Neither threshold depends on the other variable. The input is the proposition [FixedSide](SarnakK/AllLengths.lean). Deriving it from the Hecke hypothesis is a remaining arithmetic problem.

## Why a small support matters

Let $G$ be a finite additive group. For an origin $x\in G$ let $\mathcal D_s g(x)$ denote the mean over increments in $G^s$ of the product of $g$ at every vertex except the origin. Suppose $|g|\le1$, and suppose $D_0$ contains all differences of points in the support of a real function $F$. Then

$$
\left|\mathbb E_{x\in G} F(x)\mathcal D_s g(x)\right|^{2^s}
 \le \left(\frac{|D_0|}{|G|}\right)^{2^s-s-1}
        \|F\|_{U^s(G)}^{2^s}.
$$

To see this, assign each nonempty vertex set to one of its directions $j$. The corresponding group of factors is invariant under the change $x\mapsto x+k,\ h_j\mapsto h_j-k$. Cauchy–Schwarz removes that group, leaving the distinguished function $F(x+k)\overline{F(x)}$. It vanishes identically for $k\notin D_0$ and is supported in the original support for all $k$. If $u\ge0$ vanishes off $D_0$, then

$$
(\mathbb E_G u)^m\le (|D_0|/|G|)^{m-1}\mathbb E_G u^m.
$$

At step $s$ this gives $2^{s-1}-1$ additional powers of the density. Starting at zero for $s=1$ gives the exponent $2^s-s-1$. See [SparseVN](SarnakK/SparseVN.lean) and [DualCube](SarnakK/DualCube.lean).

## From two finite boxes to one estimate

Take $G=\mathcal O_K/2H\mathcal O_K$, $M=|G|$, and $1\le h\le H$. Extend the word on $Q_h$ by zero to $G$. Equality of two differences modulo $2H$ implies equality in integral coordinates. Thus, with $N=|Q_h|$,

$$
\|F\|_{U^s(G)}^{2^s}
 = \frac{\#\operatorname{Cubes}_s(Q_h)}{M^{s+1}}
   \|f\|_{U^s(Q_h)}^{2^s}
 \le \left(\frac{N}{M}\right)^{s+1}\|f\|_{U^s(Q_h)}^{2^s}.
$$

A difference set of size at most $2^D N$ suffices. Changing the origin average from $G$ to $Q_h$ costs $M/N$. The exponent of $M/N$ in the resulting bound to the power $2^s$ is exactly $2^s-(2^s-s-1)-(s+1)=0$. Consequently the small-box pairing is bounded by $2^D\|f\|_{U^s(Q_h)}$, uniformly in $H$ and $g$. This is [local_dual](SarnakK/LocalDual.lean).

Apply the dual representation on $Q_H$ itself, using the zero extension of the full word. The number of admissible cubes is bounded below by a constant times $|Q_H|^{s+1}$ by [CubeCount](SarnakK/CubeCount.lean). Slide only the origin by $Q_h$, keeping the full increment group. For fixed $h$ the boundary cost tends to zero uniformly in the word. Apply the small-box pairing bound at each translate to get [localize_cube](SarnakK/Localization.lean)

$$
\|f\|_{U^s(Q_H)}^{2^s}
 \le C_{D,s}\mathbb E_{t\in Q_H}\|f(t+\cdot)\|_{U^s(Q_h)}+o_{H\to\infty;h}(1).
$$

## The two ranges

For $H\le X$, all shifted starts $n+t$ lie in a fixed bounded region at scale $X$. For each $t$ the map $n\mapsto n+t$ is injective. For $H\ge X$, fix $n$ instead. The $H^D$ points $n+t$ lie in a fixed bounded region at scale $H$. This second estimate is pointwise in the start. Both containments are checked in [MovingCover](SarnakK/MovingCover.lean).

Either region may meet an archimedean coordinate hyperplane. First use [AnnulusTail](SarnakK/AnnulusTail.lean) to discard a set of arbitrarily small normalized size, using the bound by one. Then choose the fixed side on the larger annulus that remains. The order of these choices is used in [FixedSide.region](SarnakK/AllLengths.lean). The final root is recovered by splitting the values of the local norm at a small positive threshold. No rate uniform in the fixed side is required.
