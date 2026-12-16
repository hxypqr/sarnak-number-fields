module

public import SarnakK.PlaneKCubicLattice
public import SarnakK.PlaneKHeisWave

/-!
# Periodizing a localized test by quadratic jets
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

open Torus
variable (Q : Space r → ℝ) (χ : Space r → ℂ)

def angle (a : H r) (k : Fin r → ℤ) :=
  evalJet a (embed k) + Q (a.x + embed k)

def patch (a : H r) (k : Fin r → ℤ) : ℂ :=
  χ (a.x + embed k) * phase (angle Q a k)

def wave (a : H r) : ℂ := ∑' k, patch Q χ a k

theorem patch_right (a b : H r) (hb : Integral b) (u k : Fin r → ℤ)
    (hu : b.x = embed u) : patch Q χ (a*b) k = patch Q χ a (u+k) := by
  have h₀ : (a*b).x+embed k = a.x+embed (u+k) := by rw [mul_x,hu,embed_add,add_assoc]
  obtain ⟨m,hm⟩ := hb.eval (v := embed k) fun i => ⟨k i,rfl⟩
  have he : angle Q (a*b) k = angle Q a (u+k) + m := by
    rw [angle,angle,h₀,eval_mul,hu,embed_add,hm]
    abel
  rw [patch,patch,h₀,he,phase_periodic]

theorem wave_periodic (a b : H r) (hb : ChainLaw.IntegralAt (coord r) b) :
    wave Q χ (a*b) = wave Q χ a := by
  have h := (integral b).mp hb
  choose u hu using show ∀ i, ∃ m : ℤ, b.x i = m from h.x
  have hh (k) := patch_right Q χ a b h u k (funext hu)
  simp only [wave,hh]
  exact (Equiv.addLeft u).tsum_eq _

theorem patch_norm (a : H r) (k : Fin r → ℤ) : ‖patch Q χ a k‖ = ‖χ (a.x + embed k)‖ := by
  rw [patch,norm_mul,phase_norm,mul_one]

variable {χ}
    (hs : ∀ v, 1/4 < ‖v‖ → χ v = 0)

include hs

theorem active_lift {a : H r} (ha : wave Q χ a ≠ 0) :
    ∃ k : Fin r → ℤ, ‖a.x + embed k‖ ≤ 1/4 := by
  by_contra! h
  apply ha
  have hz (k) : patch Q χ a k = 0 := by rw [patch,hs _ (h k),zero_mul]
  simp only [wave,hz,tsum_zero]

theorem wave_at (a : H r) {k : Fin r → ℤ} (hk : ‖a.x+embed k‖ ≤ 1/2) :
    wave Q χ a = patch Q χ a k := by
  refine tsum_eq_single k fun j hj => ?_
  have hj' : 1/4 < ‖a.x+embed j‖ := by
    by_contra! hh
    apply hj
    apply distinct
    rw [← add_sub_add_left_eq_sub (embed j) (embed k) a.x]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  rw [patch,hs _ hj',zero_mul]

theorem wave_norm (hχ : ∀ v, ‖χ v‖ ≤ 1) (a : H r) : ‖wave Q χ a‖ ≤ 1 := by
  by_cases h : wave Q χ a = 0
  · rw [h,norm_zero]; exact zero_le_one
  obtain ⟨k,hk⟩ := active_lift Q hs h
  rw [wave_at Q hs a (k:=k) (by linarith),patch_norm]
  exact hχ _

end SarnakK.Hecke.CoordinateInverse.Cubic
