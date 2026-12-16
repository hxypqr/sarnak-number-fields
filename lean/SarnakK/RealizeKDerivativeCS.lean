module

public import SarnakK.RealizeKEnergy

/-!
# A directional Cauchy–Schwarz inequality for derivative correlations

The shifts (d,0) and (k,-k) remove the factors at x and x+h in turn.
The resulting four test factors form a parallelogram in the derivative
parameter. All averages are normalized.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
  {f : G → ℂ}

theorem square_average {I : Type} [Fintype I] [Nonempty I] (g : I → ℝ) :
    (𝔼 x, g x)^2 ≤ 𝔼 x, (g x)^2 := by
  simpa only [mul_one,one_pow,Fintype.expect_const] using
    (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ g (fun _ => 1))

def rootShift : G →+ G × G := AddMonoidHom.inl G G

def jointShift : G →+ G × G :=
  (AddMonoidHom.id G).prod (-(AddMonoidHom.id G))

def difference (ν : G → G → ℂ) (d h x : G) : ℂ :=
  ν (h+d) x * conj (ν h x)

def parallelogram (ν : G → G → ℂ) (d k h x : G) : ℂ :=
  difference ν d (h+k) (x + -k) * conj (difference ν d h x)

theorem correlation_bound (hf : ∀ x, ‖f x‖ ≤ 1) (ν : G → G → ℂ) :
    ‖𝔼 h, 𝔼 x, multiplicativeDiff f h x * ν h x‖^4 ≤
      𝔼 d, 𝔼 k, ‖𝔼 h, 𝔼 x, parallelogram ν d k h x‖ := by
  let F (a : G × G) := f (a.2+a.1) * ν a.1 a.2
  let B (a : G × G) := conj (f a.2)
  have hb : ∀ a, ‖B a‖ ≤ 1 := fun a => by unfold B; rw [Complex.norm_conj]; exact hf _
  have he : (𝔼 h, 𝔼 x, multiplicativeDiff f h x * ν h x) =
      𝔼 a : G × G, F a * B a := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
      mul_right_comm _ _ _
  have hcs := cs_step rootShift F B (fun _ _ => by simp [rootShift,B]) hb
  rw [he,show (4:ℕ) = 2*2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) hcs 2).trans ((square_average _).trans ?_)
  refine Finset.expect_le_expect fun d _ => ?_
  let F' (a : G × G) := difference ν d a.1 a.2
  let B' (a : G × G) := multiplicativeDiff f d (a.2+a.1)
  have he' (a : G × G) : F (a+rootShift d) * conj (F a) = F' a * B' a := by
    change f (a.2+0 + (a.1+d)) * ν (a.1+d) (a.2+0) * conj (f (a.2+a.1) * ν a.1 a.2) = _
    simp only [add_zero,← add_assoc,B',F',difference,multiplicativeDiff,map_mul]
    ring
  have hB' (a : G × G) (k : G) : B' (a+jointShift k) = B' a := by
    change multiplicativeDiff f d (a.2 + -k + (a.1+k)) = multiplicativeDiff f d (a.2+a.1)
    congr 1
    abel
  have hb' (a : G × G) : ‖B' a‖ ≤ 1 := by
    simp only [B',multiplicativeDiff,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
  simp only [he']
  refine (cs_step jointShift F' B' hB' hb').trans ?_
  refine Finset.expect_le_expect fun k _ => ?_
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact le_rfl

end SarnakK.Hecke.CoordinateInverse.Derivative
