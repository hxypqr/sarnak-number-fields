module

public import SarnakK.SignBridgeOverlap

/-!
# Duplicating a random label

The origin does not depend on the label or the steps. Removing it
by Cauchy–Schwarz introduces independent copies of the entire
labelled cube. The remaining two faces are controlled by the
one-vertex inequality.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {G ι : Type} [AddCommGroup G] [Fintype G]

def shadow (μ : Law G) (L : List (Law G)) (f : G → ℂ) (x : G) : ℂ :=
  (diff μ).avg fun u => edge L f u x

theorem mixed_shadow (μ : Law G) (L : List (Law G)) (f : G → ℂ) :
    mixed (μ::L) f = (uniform G).avg fun x => (shadow μ L f x * f x).re := by
  simp only [mixed,against,steps_cons]
  have he (x : G) : (shadow μ L f x * f x).re =
      (diff μ).avg (fun u => (steps L).avg fun t => (f x * corner (u::t) f x).re) := by
    rw [mul_comm]
    simp only [shadow,edge,Law.avg,Finset.mul_expect,Complex.re_expect]
  simp only [he]
  rw [Law.swap (uniform G) (diff μ)]
  exact Law.congr _ fun _ => Law.swap _ _ _

theorem shadow_cross (μ ν : Law G) (L R : List (Law G)) (f : G → ℂ) :
    ((uniform G).avg fun x => (shadow μ L f x * conj (shadow ν R f x)).re) =
      (diff μ).avg fun u => (diff ν).avg fun v => overlap L R f u v := by
  simp only [shadow,Law.cross_means,overlap]
  rw [Law.swap]
  exact Law.congr _ fun _ => Law.swap _ _ _

theorem duplicate (θ : Law ι) (μ : ι → Law G) (L : ι → List (Law G))
    {f : G → ℂ} (hf : UnitTest f) :
    (θ.avg fun i => mixed (μ i :: L i) f)^2 ≤
      θ.avg fun i => θ.avg fun j => (diff (μ i)).avg fun u =>
        (diff (μ j)).avg fun v => overlap (L i) (L j) f u v := by
  simp only [mixed_shadow,← shadow_cross]
  exact (uniform G).cross θ (fun x i => shadow (μ i) (L i) f x) f hf

def diagonal (θ : Law ι) (μ : ι → Law G) (t : ℕ) (f : G → ℂ) : ℝ :=
  θ.avg fun i => mixed (List.replicate t (μ i)) f

theorem replacement (θ : Law ι) (μ : ι → Law G) (n : ℕ) {f : G → ℂ} (hf : UnitTest f) :
    (diagonal θ μ (n+1) f)^(2^(2*n+1)) ≤
      θ.avg fun i => θ.avg fun j => (diff (μ i)).avg fun u => (diff (μ j)).avg fun v =>
        mixed (List.replicate n (μ i) ++ List.replicate n (μ j)) (vdiff f (u-v)) := by
  let L i := List.replicate n (μ i)
  have h := duplicate θ μ L hf
  rw [pow_succ' (2:ℕ) (2*n),pow_mul]
  simp only [diagonal,List.replicate_succ]
  refine (pow_le_pow_left₀ (sq_nonneg _) h _).trans ?_
  refine (θ.power _ _).trans (θ.mono fun i => ?_)
  refine (θ.power _ _).trans (θ.mono fun j => ?_)
  refine (Law.power _ _ _).trans (Law.mono _ fun u => ?_)
  refine (Law.power _ _ _).trans (Law.mono _ fun v => ?_)
  simpa only [L,List.length_replicate,two_mul] using overlap_bound (L i) (L j) hf u v

end SarnakK.DifferenceLaw
