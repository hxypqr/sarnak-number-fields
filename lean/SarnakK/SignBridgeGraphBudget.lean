module

public import SarnakK.SignBridgeGraphWords
public import SarnakK.SignBridgeGraphNames

/-!
# Combining polynomial numbers of names and adding cut traces
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField Filter

theorem name_budget (a b c d w : ℕ) :
    ∃ m : ℕ, ∀ᶠ D : ℕ in atTop, ∀ k : ℕ, k ≤ D →
      1+b*D^d+(b*D^a+c)+w*k+1 ≤ D^m := by
  let l := d+a+1
  refine ⟨l+1,?_⟩
  filter_upwards [eventually_ge_atTop (1+b+b+c+w+1)] with D hD
  intro k hk
  have hd : 1 ≤ D := by omega
  have h₁ : 1 ≤ D^l := one_le_pow₀ hd
  have h₂ : D^d ≤ D^l := Nat.pow_le_pow_right hd (by unfold l; omega)
  have h₃ : D^a ≤ D^l := Nat.pow_le_pow_right hd (by unfold l; omega)
  have h₄ : k ≤ D^l := hk.trans (le_self_pow₀ hd (by unfold l; omega))
  rw [pow_succ']
  refine le_trans ?_ (Nat.mul_le_mul_right (D^l) hD)
  have h₅ := Nat.mul_le_mul_left b h₂
  have h₆ := Nat.mul_le_mul_left b h₃
  have h₇ := Nat.mul_le_mul_left w h₄
  have h₈ := Nat.le_mul_of_pos_right c h₁
  linarith only [h₁,h₅,h₆,h₇,h₈]

theorem name_error {D h : ℕ} (hd : 3 ≤ D) (hh : D ≤ h) :
    2*((D:ℝ)^9)⁻¹ + (4*((D:ℝ)^8)⁻¹ + 2*((h:ℝ)^9)⁻¹) ≤ ((D:ℝ)^6)⁻¹ := by
  have hd' : 3 ≤ (D:ℝ) := by exact_mod_cast hd
  have hh' : (D:ℝ) ≤ (h:ℝ) := Nat.cast_le.mpr hh
  have hp : 0 < (D:ℝ) := by linarith
  have hp' := hp.trans_le hh'
  have hn : 1 ≤ (D:ℝ) := by linarith
  have h₁ := (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ hn (by decide : 8 ≤ 9))
  have h₂ := (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ hp.le hh' 9)
  have h₃ : 8*((D:ℝ)^8)⁻¹ ≤ ((D:ℝ)^6)⁻¹ := by
    field_simp
    nlinarith only [hd']
  linarith

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {S : Set (𝓞 K → ℂ)} {h k r t : ℕ} {δ : ℝ}

theorem name_cuts (hh : 2 ≤ h) (hδ : 0 ≤ δ)
    (hs : AffineStable S) (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1)
    (ht : r+maskDegree (Module.finrank ℚ K)*k+1 ≤ t)
    {J : Type} [Fintype J] (hc : Fintype.card J ≤ h^r)
    (n : AdmissibleTests S → J) (hn : ∀ u v, n u = n v →
      ∀ x ∈ cube e h, ‖u.val x - v.val x‖ ≤ δ) :
    HasSignedCover (cutWords e S k h) h t δ := by
  let w (i : Set.range n) := Classical.choose i.property
  have hw (u : AdmissibleTests S) : ∃ j, ∀ x ∈ cube e h, ‖u.val x - (w j).val x‖ ≤ δ := by
    let i := Set.rangeFactorization n u
    exact ⟨i,hn u (w i) (Classical.choose_spec i.property).symm⟩
  refine ⟨CutCode e h k ↥(Set.range n),inferInstance,?_,⟨cutCover hδ hs hu w hw⟩⟩
  have h₁ : 1 ≤ h := by omega
  have hcard : Fintype.card ↥(Set.range n) ≤ h^r := (Fintype.card_subtype_le _).trans hc
  have he := Nat.mul_le_mul hcard (Nat.pow_le_pow_left (cutTraces_polynomial e hh) k)
  rw [← pow_mul,← pow_add] at he
  simp only [CutCode,Fintype.card_option,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  refine le_trans ?_ (Nat.pow_le_pow_right h₁ ht)
  rw [pow_succ]
  exact (Nat.add_le_add he (one_le_pow₀ h₁)).trans
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hh)

end SarnakK.PrimeTransfer.MarkGraph
