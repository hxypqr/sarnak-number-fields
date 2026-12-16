module

public import SarnakK.RowSignLocalBudget

/-!
# Simultaneous lifting setup with two independent fixed exponents
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}


set_option maxHeartbeats 1600000 in
theorem local_setup (e : Coordinates K) (r d m : ℕ) :
    ∃ k j : ℕ, 1 ≤ k ∧ ∀ D Q X C B H T₀ : ℝ,
      2 ≤ D → D^k ≤ Q → Q ≤ X → C ≤ D^m → 1 ≤ B → B ≤ D^m →
      H ≤ X^m → T₀ ≤ D^m → ∀ {A : Stage e r},
      A.d = d → A.law.scale ≤ D^m → Q^20 ≤ A.h →
      ∀ {I P : Finset (𝓞 K)} {G : Arcs I P} {W : EdgeBook e r I P} {z : 𝓞 K → PolyR},
      Band e P Q C → NearGraph A G Q B → (∀ x ∈ I, ‖rawTime e x‖ ≤ X^m*A.h) →
      Model A I z H → LocalBook W A G T₀ →
      ∃ T : ℝ, ∃ L : Ladder A.law.scale T (d+d), 1 ≤ T ∧ W.Valid A G T (d+d) ∧
        W.ErrorBound G z d (X^j) ∧ A.Fits Q C (L.cost 51) (L.deg 51) ∧ Prices A C L (D^k) := by
  obtain ⟨F,hF,hv⟩ := local_valid e (d+d)
  obtain ⟨F',hF',he⟩ := model_error e d
  obtain ⟨k,j,hk,hb⟩ := local_budget e r d m hF hF'
  refine ⟨k,j,hk,?_⟩
  intro D Q X C B H T₀ hD hq hx hc hB hb' hh ht A ha hs hsize I P G W z band near loc model book
  have hd := one_le_two.trans hD
  have hq' := (le_self_pow₀ hd (Nat.ne_of_gt hk)).trans hq
  have h₁ := hd.trans hq'
  have hw := hv (A := A) (by rw [ha]) band hB near model book
  have hT := initialCost_one band.one hB hF book.one (d+d)
  obtain ⟨L,hp,herr⟩ := hb D Q X C B H T₀ hD hq' hx band.one hc hB hb'
    model.nonneg hh book.one ht ha hs
  refine ⟨_,L,hT,hw,?_,hp.fits hT h₁ hq hsize,hp⟩
  have hq'' : Q ≤ A.h := (le_self_pow₀ h₁ (by decide : (20:ℕ) ≠ 0)).trans hsize
  have h := he ha band h₁ hq'' loc model hw
  rw [ha] at h
  exact fun a h₀ i => (h a h₀ i).trans herr

end SarnakK.SimLift
