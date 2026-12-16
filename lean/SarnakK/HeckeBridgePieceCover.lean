module

public import SarnakK.HeckeBridgePiece

/-!
# Polynomial signed covers from an initial family of wave codes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

def CubeCodes (e : Coordinates K) (S : Set Test) (k : ℕ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ H^k ∧
    ∃ w : J → AdmissibleTests S, ∀ u : AdmissibleTests S, ∃ j,
      ∀ x ∈ cube e H, ‖u.val x - (w j).val x‖ ≤ (H : ℝ)⁻¹

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {H h k : ℕ}
    {T : Finset ℂ} {J : Type}

abbrev PieceCode (e : Coordinates K) (H h : ℕ) (T : Finset ℂ) (J : Type) :=
  Option (↥(cube e H) × ↥(cube e h) × ↥T × J)

def pieceCover (hh : 0 < h) (hle : h ≤ H)
    (hT : ∀ z ∈ T, ‖z‖ = 1)
    (hphase : ∀ c : ℂ, ‖c‖ = 1 → ∃ z ∈ T, ‖c-z‖ ≤ (h : ℝ)⁻¹)
    (w : J → AdmissibleTests S)
    (hw : ∀ u : AdmissibleTests S, ∃ j, ∀ x ∈ cube e H,
      ‖u.val x - (w j).val x‖ ≤ (H : ℝ)⁻¹) :
    SignedCover (pieceWords e S H h) (PieceCode e H h T J) (2*(h : ℝ)⁻¹) where
  word
    | none => 0
    | some (a,b,c,j) => pieceWave e H h a b c.val (w j).val
  cost := by
    rintro (_ | ⟨a,b,c,j⟩)
    · exact WaveCost.increase zero_le_one WaveCost.zero
    exact WaveCost.atom ⟨a,b,c.val,w j,hT _ c.property,rfl⟩
  cover := by
    intro u hu
    rcases hu with rfl|hu
    · refine ⟨none,fun v => ?_⟩
      simp
    have hm : u ∈ pieceWords e S H h :=
      hu.elim id (fun hneg => neg_neg u ▸ pieceWords_neg _ hneg)
    obtain ⟨a,b,c,f,hc,rfl⟩ := hm
    obtain ⟨j,hj⟩ := hw f
    obtain ⟨z,hz,hz'⟩ := hphase c hc
    refine ⟨some (a,b,⟨z,hz⟩,j),?_⟩
    intro v
    rw [norm_sub_rev]
    exact piece_close (w' := w j) (by positivity) hc hz' (fun x hx =>
      (hj x hx).trans (inv_anti₀ (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hle))) v

theorem piece_card (e : Coordinates K) [Fintype J] (hh : 2 ≤ h) (hle : H ≤ h^2)
    (ht : T.card ≤ h^3) (hj : Fintype.card J ≤ H^k) :
    Fintype.card (PieceCode e H h T J) ≤ h^(2*dK+(dK+(3+2*k))+1) := by
  let m := 2*dK+(dK+(3+2*k))
  have hb : 1 ≤ h^m := one_le_pow₀ (by omega)
  have ht' : H^dK * (h^dK * (T.card * Fintype.card J)) ≤ h^m := by
    unfold m
    rw [pow_add,pow_add,pow_add,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hle _)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul ht (hj.trans (Nat.pow_le_pow_left hle _))))
  simp only [PieceCode,Fintype.card_option,Fintype.card_prod,Fintype.card_coe,card_cube]
  rw [pow_succ]
  change _ ≤ h^m*h
  exact (Nat.add_le_add ht' hb).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hh)

theorem CubeCodes.pieces (h : CubeCodes e S k) :
    ∀ᶠ h : ℕ in atTop, ∀ H : ℕ, h ≤ H → H ≤ h^2 →
      ∃ (T : Type) (_ : Fintype T), Fintype.card T ≤ h^(2*dK+(dK+(3+2*k))+1) ∧
        Nonempty (SignedCover (pieceWords e S H h) T (2*(h : ℝ)⁻¹)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [phase_codes,eventually_ge_atTop N,eventually_ge_atTop 2] with h hp hn hh
  intro H h₁ h₂
  obtain ⟨T,hT,ht,hphase⟩ := hp
  obtain ⟨J,hJ,hj,w,hw⟩ := hN H (hn.trans h₁)
  let _ := hJ
  refine ⟨PieceCode e H h T J,inferInstance,piece_card e hh h₂ ht hj,?_⟩
  exact ⟨pieceCover (by omega) h₁ hT hphase w hw⟩

end SarnakK.PrimeTransfer
