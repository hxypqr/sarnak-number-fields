module

public import SarnakK.HeckeBridgeSelection

/-!
# A common pair of early bands for two test dictionaries
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "Test" => (𝓞 K → ℂ)

def BallSupply.Disc (S : Finset (𝓞 K)) (J : Finset ℕ) (B : Set Test) (η : ℝ) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ X ∈ B, ∀ Y ∈ B,
    let Z := fun n => X n * conj (Y n)
    twoMarkError S (A.T (2^i)) (A.T (2^j)) Z ≤ η ∧
    oneMarkError S (A.T (2^i)) Z ≤ η ∧ oneMarkError S (A.T (2^j)) Z ≤ η

structure BallSupply.Dictionary (S : Finset (𝓞 K)) (J : Finset ℕ)
    (B : Set Test) (η : ℝ) : Prop where
  ne : B.Nonempty
  out : ∀ X ∈ B, ∀ x ∉ S, X x = 0
  unit : ∀ X ∈ B, ∀ x, ‖X x‖ ≤ 1
  disc : A.Disc S J B η

theorem BallSupply.Dictionary.finite {A : BallSupply K} {S : Finset (𝓞 K)}
    {J : Finset ℕ} {B : Set Test} {η : ℝ} (h : A.Dictionary S J B η) :
    ∀ X ∈ B, (Function.support X).Finite := by
  intro X hX
  exact S.finite_toSet.subset fun x hx => Classical.byContradiction fun h' => hx (h.out X hX x h')

def BallSupply.ThreeRemoval (H : BallSupply K) (L τ Y η : ℝ) (D₀ N : ℕ) : Prop :=
    ∀ D n b ℓ t u : ℕ, A.LateRanges D t u → N ≤ n → D₀*n ≤ b → 2*ℓ ≤ n → b ≤ t →
    ∀ X Z : ℝ, Y ≤ X → Y ≤ Z → normCeiling K (D*u)^4 ≤ X → normCeiling K (D*u)^4 ≤ Z →
    ∀ B B' : Set Test, H.Dictionary (annulus K L X) (Finset.Ico (n-ℓ) b) B η →
    H.Dictionary (annulus K L Z) (Finset.Ico (n-ℓ) b) B' η →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∃ i ∈ Finset.Ico n b,
      (∀ W ∈ B, |bandLoss P Q (H.T (2^i)) W| ≤ τ) ∧
      (∀ W ∈ B, |bandLoss P Q (H.T (2^(i-ℓ))) W| ≤ τ) ∧
      (∀ W ∈ B', |bandLoss P Q (H.T (2^i)) W| ≤ τ)

set_option maxHeartbeats 1500000 in
theorem BallSupply.BandRemoval.three {A H : BallSupply K} {L τ Y η : ℝ} {D₀ N : ℕ}
    (h : A.BandRemoval H L τ Y η D₀ N) :
    A.ThreeRemoval H L τ Y η D₀ N := by
  intro D n b ℓ t u hLate hn hb hℓ ht X Z hX hZ hx hz B B' hB hB' P Q
  let R (a : Fin 4) := if a.val < 2 then X else Z
  let F (a : Fin 4) := if a.val < 2 then B else B'
  let j (a : Fin 4) (k : ℕ) := if a.val % 2 = 0 then k else k-ℓ
  let s := Finset.Ico n b
  let J := Finset.Ico (n-ℓ) b
  have hf (a : Fin 4) : H.Dictionary (annulus K L (R a)) J (F a) η := by
    unfold F R
    split
    · exact hB
    · exact hB'
  have hj (a : Fin 4) (k : ℕ) (_ : k ∈ s) : j a k ∈ ({k,k-ℓ} : Finset ℕ) := by
    unfold j
    split <;> simp
  have hmem (a : Fin 4) (k : ℕ) (hk : k ∈ s) : j a k ∈ J := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
    apply Finset.mem_Ico.mpr
    unfold j
    split <;> omega
  have hdisc : CrossDiscrepancy (fun a => annulus K L (R a)) (H.bands j)
      s (fun a _ => F a) η := by
    intro a i hi k hk hik
    refine (hf a).disc _ (hmem a i hi) _ (hmem a k hk) ?_
    have hi' := (Finset.mem_Ico.mp hi).1
    have hk' := (Finset.mem_Ico.mp hk).1
    unfold j
    split <;> omega
  obtain ⟨i,hi,hr⟩ := h D n b ℓ t u hLate hn hb hℓ ht R
    (fun a => by unfold R; split <;> assumption) (fun a => by unfold R; split <;> assumption)
    j hj (fun a _ => F a) (fun a _ => (hf a).ne) (fun a _ _ => (hf a).out)
    (fun a _ _ => (hf a).unit) hdisc
  exact ⟨i,hi,hr 0,hr 1,hr 2⟩

set_option maxHeartbeats 1500000 in
theorem BallSupply.remove_three (H : BallSupply K) (hr : H.r ≤ A.r)
    (e : Coordinates K) {L τ : ℝ} (hL : 1 < L) (hτ : 0 < τ) :
    ∃ D₀ N : ℕ, 1 < D₀ ∧ ∃ Y η : ℝ, 0 < η ∧
    ∀ D n b ℓ t u : ℕ, A.LateRanges D t u → N ≤ n → D₀*n ≤ b → 2*ℓ ≤ n → b ≤ t →
    ∀ X Z : ℝ, Y ≤ X → Y ≤ Z → normCeiling K (D*u)^4 ≤ X → normCeiling K (D*u)^4 ≤ Z →
    ∀ B B' : Set Test, H.Dictionary (annulus K L X) (Finset.Ico (n-ℓ) b) B η →
    H.Dictionary (annulus K L Z) (Finset.Ico (n-ℓ) b) B' η →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∃ i ∈ Finset.Ico n b,
      (∀ W ∈ B, |bandLoss P Q (H.T (2^i)) W| ≤ τ) ∧
      (∀ W ∈ B, |bandLoss P Q (H.T (2^(i-ℓ))) W| ≤ τ) ∧
      (∀ W ∈ B', |bandLoss P Q (H.T (2^i)) W| ≤ τ) := by
  obtain ⟨D₀,N,hD₀,Y,η,hη,h⟩ := A.remove_bands H hr e hL hτ
  exact ⟨D₀,N,hD₀,Y,η,hη,BallSupply.BandRemoval.three (A := A) (H := H) (L := L)
    (τ := τ) (Y := Y) (η := η) (D₀ := D₀) (N := N) h⟩

end SarnakK.Hecke
