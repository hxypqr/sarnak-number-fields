module

public import SarnakK.RealizeKPhase

/-!
# A long separated progression in a small-dimensional torus

The first 2^r points of the progression with coordinates of frequencies
1/2, 1/4, ..., 1/2^r are pairwise separated by two in the sup chordal
metric. An odd digit of the difference supplies antipodal coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Torus
open Malcev Real
open scoped Classical BigOperators

variable {r N : ℕ}

theorem phase_half : phase (1/2) = -1 := by
  rw [phase,show 2*π*(1/2) = π by ring,Circle.coe_exp,Complex.exp_pi_mul_I]

theorem binary_sep (r : ℕ) (n : ℤ) (hne : n ≠ 0) (h : n.natAbs < 2^r) :
    ∃ j < r, phase ((n:ℝ) / 2^(j+1)) = -1 := by
  induction r generalizing n with
  | zero => simp only [pow_zero] at h; omega
  | succ r ih =>
    rcases Int.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
    · rw [pow_succ] at h
      obtain ⟨j,hj,he⟩ := ih m (by omega) (by omega)
      refine ⟨j+1,by omega,?_⟩
      rw [Int.cast_add,pow_succ _ (j+1),show ((m:ℝ)+m)/(2^(j+1)*2) = m/2^(j+1) by ring,he]
    refine ⟨0,by omega,?_⟩
    push_cast
    rw [show (2*(m:ℝ)+1)/2^(0+1:ℕ) = 1/2 + m by ring,phase_periodic,phase_half]

def embed (x : GroupAt r) : Fin r → ℂ := fun i => phase (x.toAdd i)

theorem embed_norm (x : GroupAt r) : ‖embed x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr fun _ => (phase_norm _).le

theorem embed_lip (x y : GroupAt r) :
    dist (embed x) (embed y) ≤ 8 * ‖x.toAdd + -y.toAdd‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (phase_lip _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Real.norm_eq_abs,sub_eq_add_neg]
  exact norm_le_pi_norm (x.toAdd + -y.toAdd) i

def frequency (r : ℕ) : Space r := fun i => 1 / 2^(i.val+1)

def sample (r : ℕ) (x : ℤ) := embed (linear (frequency r) x)

theorem sample_separation (hr : N ≤ 2^r) {x y : ℤ} (hx : x ∈ positiveInterval N)
    (hy : y ∈ positiveInterval N) (hne : x ≠ y) :
    2 ≤ dist (sample r x) (sample r y) := by
  simp only [positiveInterval,Finset.mem_Icc] at hx hy
  obtain ⟨j,hj,h⟩ := binary_sep r (x-y) (sub_ne_zero.mpr hne) (by omega)
  let i : Fin r := ⟨j,hj⟩
  have he : phase ((x:ℝ)*frequency r i) = -phase ((y:ℝ)*frequency r i) := by
    rw [show (x:ℝ)*frequency r i = ((x-y:ℤ):ℝ) / 2^(j+1) + (y:ℝ)*frequency r i by
      simp only [frequency,i,Int.cast_sub]
      ring,phase_add,h,neg_one_mul]
  rw [dist_eq_norm]
  refine le_trans ?_ (norm_le_pi_norm (sample r x - sample r y) i)
  change 2 ≤ ‖phase ((x:ℝ)*frequency r i) - phase ((y:ℝ)*frequency r i)‖
  rw [he,neg_sub_left,← two_mul,norm_neg,norm_mul,phase_norm,Complex.norm_ofNat,mul_one]

end SarnakK.Hecke.CoordinateInverse.Torus
