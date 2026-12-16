module

public import SarnakK.SignBridgeGraphFreeze
public import SarnakK.SignBridgeGraphNetwork

/-!
# Selecting the terminal network and controlling every discarded edge
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open SimLift

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H N J D : ℕ}
    {A : BallSupply K} {B L X θ C M δ β c : ℝ} {P : Finset (𝓞 K)}
variable {Z R : Finset (𝓞 K)} {Q : ℕ} {F : ↥Z → 𝓞 K → ℂ}
    {E E' : Finset ((↥Z × ↥R) × (↥Z × ↥R))}

set_option maxHeartbeats 1600000 in
theorem Rich.select {γ : Type} (h : Rich Z R E F H Q N L X B C θ)
    (hp : ∀ p ∈ R, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑R)
    (ht : 0 < θ) (hC : 0 < C)
    {bad : ↥Z → Finset (𝓞 K)} {m : ℕ} (hb : ∀ z, (bad z).card ≤ m)
    (hm : C * ((8*m + 2*dK:ℕ):ℝ) ≤ θ * R.card)
    (D : Finset γ) (colour : (↥Z × ↥R) × (↥Z × ↥R) → γ)
    (hc : ∀ a ∈ E, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val →
      a.1.2.val ∉ bad a.1.1 → a.2.2.val ∉ bad a.2.1 → colour a ∈ D) :
    let δ := θ/2/((8*D.card:ℕ):ℝ)
    ∃ t ∈ D, ∃ side : ↥Z → Bool, ∃ U ⊆ E,
      Rich Z R U F H Q N L X B C δ ∧
      (∃ W : Finset (𝓞 K), Network (I := Z) (P := R) U W (δ/C)) ∧
      ∀ a ∈ U, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val ∧
        a.1.2.val ∉ bad a.1.1 ∧ a.2.2.val ∉ bad a.2.1 ∧
        ((side a.1.1 = true ∧ side a.2.1 = false ∧ colour a = t) ∨
         (side a.2.1 = true ∧ side a.1.1 = false ∧ colour a.swap = t)) := by
  intro δ
  have hm₁ := (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_add_left (2*dK) (8*m))) hC.le).trans hm
  have hm₂ : C * ((4*m:ℕ):ℝ) ≤ θ/2 * R.card := by
    have he := (mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_add_right (8*m) (2*dK))) hC.le).trans hm
    push_cast at he ⊢
    linarith only [he]
  have h' := h.disjoint hp hi ht.le hC hm₁
  obtain ⟨t,hD,s,U,hu,hg,_,hs⟩ := h'.freeze (by positivity) hC hb hm₂ D colour (by
    intro a ha
    obtain ⟨h₀,h₁,h₂⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp h₀
    exact hc a h₃ h₄ h₁ h₂)
  have hd (a) (ha : a ∈ U) := (Finset.mem_filter.mp (hu ha)).2
  have hp' := Finset.card_pos.mpr (show D.Nonempty from ⟨_,hD⟩)
  obtain ⟨W,hw,_⟩ := hg.network hp hi (by positivity) hC hd
  exact ⟨t,hD,s,U,hu.trans (Finset.filter_subset _ _),hg,⟨W,hw⟩,
    fun a ha => ⟨hd a ha,hs a ha⟩⟩

end SarnakK.PrimeTransfer.MarkGraph
