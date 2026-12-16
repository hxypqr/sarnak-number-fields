module

public import SarnakK.RowSignParts
public import SarnakK.DigitInverse

/-!
# One real detector for complex-valued functions on a high-rank box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField Filter

theorem complex_to_component (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {A G : Type} [AddCommGroup A] [AddCommGroup G]
      [Fintype G] {B : Finset A} {ρ : A →+ G}, PreservesDiff B ρ →
      ∀ f : A → ℂ, η ≤ complexBoxUniformity B (n+1) f →
        θ ≤ boxUniformity B (n+1) (fun x => (f x).re) ∨
        θ ≤ boxUniformity B (n+1) (fun x => (f x).im) := by
  let m := 2^(n+1)
  have hm : 0 < m := by unfold m; positivity
  have hc := cubeSplitCost_pos n
  let θ := (η^m / (2*cubeSplitCost n)) ^ ((m:ℝ)⁻¹)
  have hθ : 0 < θ := by unfold θ; positivity
  have he : cubeSplitCost n * (θ^m + θ^m) = η^m := by
    unfold θ
    rw [Real.rpow_inv_natCast_pow (by positivity) hm.ne']
    field_simp
    ring
  refine ⟨θ,hθ,?_⟩
  intro A G _ _ _ B ρ hB f hu
  by_contra! h
  have hr := pow_lt_pow_left₀ h.1 (boxUniformity_nonneg _ (Nat.succ_pos n) _) hm.ne'
  have hi := pow_lt_pow_left₀ h.2 (boxUniformity_nonneg _ (Nat.succ_pos n) _) hm.ne'
  have hh := (pow_le_pow_left₀ hη.le hu m).trans (complexBoxUniformity_parts hB n f)
  exact hh.not_gt ((mul_lt_mul_of_pos_left (add_lt_add hr hi) hc).trans_eq he)

variable {K : Type} [Field K] [NumberField K]

/-- Apply the interval inverse only after the verified digit embedding
of the number-field cube. Real and imaginary tests use a common index. -/
theorem complex_detection_of_interval (e : Coordinates K) {s : ℕ} (hs : 2 ≤ s)
    {W : ℕ → Set (ℤ → ℂ)} (hi : IntervalInverse W s) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ f : 𝓞 K → ℂ, (∀ x, ‖f x‖ ≤ 1) →
        η ≤ complexBoxUniformity (cube e N) s f →
        ∃ v ∈ pulledTests e W k, (∀ x, ‖v x‖ ≤ 1) ∧
          (δ ≤ ‖𝔼 x ∈ cube e N, ((f x).re : ℂ) * v x‖ ∨
           δ ≤ ‖𝔼 x ∈ cube e N, ((f x).im : ℂ) * v x‖) := by
  cases s with
  | zero => omega
  | succ n =>
    obtain ⟨θ,hθ,h⟩ := complex_to_component n hη
    obtain ⟨k,δ,hδ,hd⟩ := box_inverse_of_interval e hs hi θ hθ
    refine ⟨k,δ,hδ,?_⟩
    filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with N hN hpos
    intro f hf hu
    have hq : 0 < 2*N := by positivity
    have := modRing_finite K hq
    let _ := Fintype.ofFinite (ModRing K (2*N))
    rcases h (preservesDiff_cube e (q := 2*N) le_rfl) f hu with hr|hi'
    · obtain ⟨v,hv,h₁,h₂⟩ := hN _ (fun x => (Complex.abs_re_le_norm _).trans (hf x)) hr
      exact ⟨v,hv,h₁,Or.inl h₂⟩
    · obtain ⟨v,hv,h₁,h₂⟩ := hN _ (fun x => (Complex.abs_im_le_norm _).trans (hf x)) hi'
      exact ⟨v,hv,h₁,Or.inr h₂⟩

end SarnakK
