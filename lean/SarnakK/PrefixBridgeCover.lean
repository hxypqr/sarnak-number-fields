module

public import SarnakK.RowEnclosure
public import SarnakK.LawEntropyReindex
public import SarnakK.Transversal

/-!
# Constructing row charts in the smaller box

In every class represented by a site, choose one of its sites as
the representative. The difference to any other site in that class
is divisible by the multiplier, and the inverse norm controls the
index of the quotient in the lower word.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw Metric PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "X" => (Fin (Module.finrank ℚ K) → ℝ)
variable {V J : Type} {m : Ideal (𝓞 K)} {a : 𝓞 K}

omit [NumberField K] in
theorem prefix_row_rep (m : Ideal (𝓞 K)) (v : V → 𝓞 K) :
    ∃ f : (𝓞 K ⧸ m) → 𝓞 K, (∀ b, Ideal.Quotient.mk m (f b) = b) ∧
      ∀ x, ∃ y, v y = f (Ideal.Quotient.mk m (v x)) := by
  have h (b : 𝓞 K ⧸ m) : ∃ z : 𝓞 K, Ideal.Quotient.mk m z = b ∧
      ((∃ x, Ideal.Quotient.mk m (v x) = b) → ∃ y, v y = z) := by
    by_cases hb : ∃ x, Ideal.Quotient.mk m (v x) = b
    · obtain ⟨x,hx⟩ := hb
      exact ⟨v x,hx,fun _ => ⟨x,rfl⟩⟩
    · obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨z,hz,fun hh => (hb hh).elim⟩
  choose f hf hmem using h
  exact ⟨f,hf,fun x => hmem _ ⟨x,rfl⟩⟩

omit [NumberField K] in
theorem prefix_row_chart (ha : a ≠ 0) (hm : Ideal.span {a} = m)
    (v : V → 𝓞 K) (u : J → 𝓞 K)
    (hi : ∀ x y b, v x - v y = a*b → ∃ j, u j = b) :
    Nonempty (RowCover m a v u) := by
  obtain ⟨f,hf,hmem⟩ := prefix_row_rep m v
  have h (x) : ∃ j, v x = f (Ideal.Quotient.mk m (v x)) + a*u j := by
    obtain ⟨y,hy⟩ := hmem x
    have hc : Ideal.Quotient.mk m (v x) = Ideal.Quotient.mk m (v y) := by rw [hy,hf]
    have hd : v x - v y ∈ Ideal.span {a} := hm.symm ▸ (Ideal.Quotient.eq.mp hc)
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hd
    obtain ⟨j,hj⟩ := hi x y b hb
    exact ⟨j,by rw [hj,← hy,← hb,add_sub_cancel]⟩
  choose index hindex using h
  exact ⟨⟨ha,hm,f,hf,index,hindex⟩⟩

variable {e : Coordinates K} {r C H L : ℝ}

theorem prefix_row_enclosed (ha : a ≠ 0) (hm : Ideal.span {a} = m)
    (v : V → 𝓞 K) (hr : 0 < r) (hc : 0 ≤ C) (hh : 0 ≤ H)
    (h : ∀ x : X, r * ‖x‖ ≤ C * ‖timeMul e a x‖)
    (hd : ∀ x y, ‖rawTime e (v x - v y)‖ ≤ L)
    (hs : C * L ≤ r * H) :
    Nonempty (RowCover m a v (Subtype.val : ↥(centredBox e H) → 𝓞 K)) := by
  refine prefix_row_chart ha hm v _ ?_
  intro x y b hb
  have hi : b ∈ centredBox e H := by
    rw [raw_centred e hh]
    refine le_of_mul_le_mul_left ((h _).trans ?_) hr
    rw [timeMul_raw,← hb]
    exact (mul_le_mul_of_nonneg_left (hd x y) hc).trans hs
  exact ⟨⟨b,hi⟩,rfl⟩

theorem prefix_cube_diameter (e : Coordinates K) {N : ℕ} (x y : ↥(cube e N)) :
    ‖rawTime e (x.val - y.val)‖ ≤ N := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  change ‖(e (x.val - y.val) i : ℝ)‖ ≤ (N : ℝ)
  simpa only [Real.norm_eq_abs,neg_sub_neg] using neg_cube_diameter e y x i

theorem prefix_link_inside (hr : 0 < r) (hc : 0 ≤ C)
    (h : ∀ x : X, r * ‖x‖ ≤ C * ‖timeMul e a x‖)
    (hs : C * L ≤ r * H) :
    (timeMul e a) ⁻¹' closedBall (0 : X) L ⊆ closedBall 0 H := by
  intro x hx
  rw [Set.mem_preimage,mem_closedBall,dist_zero_right] at hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_mul_le_mul_left ((h x).trans ((mul_le_mul_of_nonneg_left hx hc).trans hs)) hr

end SarnakK.OrdinaryLaw
