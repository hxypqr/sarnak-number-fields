module

public import SarnakK.PlaneKWWeight

/-!
# A quantitative boundary estimate for translates of a coordinate cube
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

theorem power_loss {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (n : ℕ) :
    (b^n - a^n)*b ≤ n*(b-a)*b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb' := ha.trans hb
    have h := mul_le_mul_of_nonneg_right ih hb'
    have h' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb n) (sub_nonneg.mpr hb)) hb'
    rw [Nat.cast_succ,pow_succ,pow_succ]
    linarith only [h,h']

theorem sum_loss {X : Type} {S T : Finset X} (hs : S ⊆ T) {f : X → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ x ∈ T, f x) - ∑ x ∈ S, f x‖ ≤ (T.card:ℝ)-S.card := by
  rw [← Finset.sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hf x).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_sdiff_of_subset hs,
    Nat.cast_sub (Finset.card_le_card hs)]

def offset (e : Coordinates K) (i : J) (r : ℕ) := r • timeBasis e i

theorem offset_coord (e : Coordinates K) (i j : J) (r : ℕ) :
    e (offset e i r) j = if j = i then (r:ℤ) else 0 := by
  rw [offset,map_nsmul,Pi.smul_apply,timeBasis,e.apply_symm_apply]
  by_cases h : j = i <;> simp [h]

theorem offset_raw (e : Coordinates K) (i : J) (r : ℕ) :
    rawTime e (offset e i r) = Pi.single i (r:ℝ) := by
  funext j
  change (e (offset e i r) j : ℝ) = _
  rw [offset_coord]
  simp [Pi.single_apply]

theorem offset_norm (e : Coordinates K) (i : J) (r : ℕ) :
    ‖rawTime e (offset e i r)‖ ≤ r := by
  rw [offset_raw]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  by_cases h : j = i <;> simp [h]

theorem mean_shift (e : Coordinates K) {L r : ℕ} (hL : 0 < L) (hr : r ≤ L)
    {f : 𝓞 K → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (i : J) :
    ‖mean e L (fun x => f (x+offset e i r))-mean e L f‖ ≤ 2*dK*r/(L:ℝ) := by
  let g := fun x => x+offset e i r
  let S := cube e (L-r)
  let T := cube e L
  have hs : S ⊆ T := by
    intro x hx
    refine (mem_cube_coords ..).mpr fun j => ?_
    have h := (mem_cube_coords ..).mp hx j
    omega
  have hs' : S.image g ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    refine (mem_cube_coords ..).mpr fun j => ?_
    have h := (mem_cube_coords ..).mp hx j
    unfold g
    rw [map_add,Pi.add_apply,offset_coord]
    split <;> omega
  have hg : Function.Injective g := fun _ _ he => add_right_cancel he
  have h₁ := sum_loss hs (f:=f ∘ g) (fun x => hf _)
  have h₂ := sum_loss hs' hf
  rw [Finset.sum_image hg.injOn,Finset.card_image_of_injective _ hg] at h₂
  rw [norm_sub_rev] at h₂
  have hh := (norm_sub_le_norm_sub_add_norm_sub (∑ x ∈ T, f (g x))
    (∑ x ∈ S, f (g x)) (∑ x ∈ T, f x)).trans (add_le_add h₁ h₂)
  simp only [S,T,card_cube,Nat.cast_pow,Nat.cast_sub hr] at hh
  rw [mean,mean,Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,
    ← sub_div,norm_div,Complex.norm_natCast,card_cube,Nat.cast_pow]
  have hr' : (r:ℝ) ≤ L := by exact_mod_cast hr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  have h₀ := power_loss (sub_nonneg.mpr hr') (sub_le_self _ (Nat.cast_nonneg r)) dK
  rw [sub_sub_cancel] at h₀
  linarith only [h₀]

end SarnakK.PrimeTransfer.MarkGraph.Weyl
