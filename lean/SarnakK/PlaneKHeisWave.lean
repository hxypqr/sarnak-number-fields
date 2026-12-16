module

public import SarnakK.PlaneKHeisTable
public import SarnakK.PlaneKHeisForm

/-!
# Periodized quadratic patches on the Heisenberg nilmanifold

The correction y·k is essential when the horizontal block is translated
through a fundamental domain. The support hypothesis guarantees that at
most one summand can be nonzero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Heisenberg
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r D : ℕ}
open Torus

variable (Q : Fin r → Fin r → ℝ) (χ : Space r → ℂ)

def angle (a : H r) (k : Fin r → ℤ) :=
  a.z + pair a.y (embed k) + quad Q (a.x + embed k)

def patch (a : H r) (k : Fin r → ℤ) : ℂ :=
  χ (a.x + embed k) * phase (angle Q a k)

def wave (a : H r) : ℂ := ∑' k, patch Q χ a k

theorem patch_right (a : H r) (u v : Fin r → ℤ) (w : ℤ) (k : Fin r → ℤ) :
    patch Q χ (a*⟨embed u,embed v,w⟩) k = patch Q χ a (u+k) := by
  have h₀ : (a*⟨embed u,embed v,w⟩).x + embed k = a.x + embed (u+k) := by
    rw [embed_add,← add_assoc]
    rfl
  have he : angle Q (a*⟨embed u,embed v,w⟩) k =
      angle Q a (u+k) + ((w+∑ i, v i*k i : ℤ):ℝ) := by
    rw [angle,angle,h₀,Int.cast_add,← pair_embed]
    change a.z+w+pair a.y (embed u)+pair (a.y+embed v) (embed k)+quad Q (a.x+embed (u+k)) = _
    rw [embed_add,pair_add_left,pair_add_right]
    abel
  rw [patch,patch,h₀,he,phase_periodic]

theorem wave_periodic (a b : H r) (hb : ChainLaw.IntegralAt (coord r) b) :
    wave Q χ (a*b) = wave Q χ a := by
  obtain ⟨u,v,w,rfl⟩ := (integral b).mp hb
  simp only [wave,patch_right]
  exact (Equiv.addLeft u).tsum_eq _

theorem patch_norm (a : H r) (k : Fin r → ℤ) : ‖patch Q χ a k‖ = ‖χ (a.x + embed k)‖ := by
  rw [patch,norm_mul,phase_norm,mul_one]

theorem distinct (v w : Fin r → ℤ) (h : ‖embed v-embed w‖ < 1) : v = w := by
  funext i
  have h₀ := (abs_coord (embed v-embed w) i).trans_lt h
  simp only [Pi.sub_apply,embed,← Int.cast_sub,← Int.cast_abs] at h₀
  have h₁ : |v i-w i| < 1 := by exact_mod_cast h₀
  rw [abs_lt] at h₁
  omega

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

end SarnakK.Hecke.CoordinateInverse.Heisenberg
