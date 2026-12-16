module

public import SarnakK.HeckeBridgeProfiles
public import SarnakK.HeckeBridgeBudget
public import SarnakK.HeckeBridgeDiscrepancy
public import SarnakK.HeckeBridgeVariance

/-!
# Simultaneous removal on the two lower annuli

The index ratio, discrepancy tolerance and size threshold are chosen
before either lower length and before the admissible test classes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "Test" => (𝓞 K → ℂ)

def CrossDiscrepancy (S : Fin 4 → Finset (𝓞 K)) (U : Fin 4 → ℕ → Finset (𝓞 K))
    (s : Finset ℕ) (D : Fin 4 → ℕ → Set Test) (η : ℝ) : Prop :=
  ∀ a, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ X ∈ D a i, ∀ Y ∈ D a j,
    let Z := fun n => X n * conj (Y n)
    twoMarkError (S a) (U a i) (U a j) Z ≤ η ∧
    oneMarkError (S a) (U a i) Z ≤ η ∧ oneMarkError (S a) (U a j) Z ≤ η

def BallSupply.BandBudget (A : BallSupply K) (C F τ δ : ℝ) (D N : ℕ) : Prop :=
    ∀ n b ℓ : ℕ, N ≤ n → D*n ≤ b → 2*ℓ ≤ n →
    ∀ j : Fin 4 → ℕ → ℕ, (∀ a, ∀ i ∈ Finset.Ico n b, j a i ∈ ({i,i-ℓ} : Finset ℕ)) →
    let s := Finset.Ico n b
    let U := A.bands j
    ∃ w : ℕ → ℝ, ∃ M : ℝ, (∀ i ∈ s, 0 ≤ w i) ∧
      (∀ a, ∀ i ∈ s, 0 < realMass (U a i) ∧ realMass (U a i) ≤ 1 ∧ w i ≤ realMass (U a i)) ∧
      (∀ a, ∑ i ∈ s, realMass (U a i) ≤ M) ∧
      4 * (1 * ((C + δ * M) * F)) < (∑ i ∈ s, w i) * τ^2

def BallSupply.BandRemoval (H : BallSupply K) (L τ Y η : ℝ) (D₀ N : ℕ) : Prop :=
    ∀ D n b ℓ t u : ℕ, A.LateRanges D t u → N ≤ n → D₀*n ≤ b → 2*ℓ ≤ n → b ≤ t →
    ∀ X : Fin 4 → ℝ, (∀ a, Y ≤ X a) → (∀ a, normCeiling K (D*u)^4 ≤ X a) →
    ∀ j : Fin 4 → ℕ → ℕ, (∀ a, ∀ i ∈ Finset.Ico n b, j a i ∈ ({i,i-ℓ} : Finset ℕ)) →
    let s := Finset.Ico n b
    let U := H.bands j
    let S := fun a => annulus K L (X a)
    ∀ B : Fin 4 → ℕ → Set Test, (∀ a i, (B a i).Nonempty) →
    (∀ a, ∀ i ∈ s, ∀ Z ∈ B a i, ∀ x ∉ S a, Z x = 0) →
    (∀ a, ∀ i ∈ s, ∀ Z ∈ B a i, ∀ x, ‖Z x‖ ≤ 1) →
    CrossDiscrepancy S U s B η →
    ∃ i ∈ s, ∀ a, ∀ Z ∈ B a i,
      |bandLoss (dyadicRange A.T D t) (dyadicRange A.T D u) (U a i) Z| ≤ τ

set_option maxHeartbeats 1900000 in
theorem BallSupply.removal_constants (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ C F Y : ℝ, 0 < C ∧ 0 < F ∧ ∀ H : BallSupply K, H.r ≤ A.r →
    ∀ {τ δ : ℝ} {D₁ N₁ : ℕ}, 0 < τ → 0 < δ → H.BandBudget C F τ δ D₁ N₁ →
    A.BandRemoval H L τ Y (δ/3) D₁ N₁ := by
  obtain ⟨C,hC,hv⟩ := band_variance e hL
  obtain ⟨F,hF,hf⟩ := two_band_annulus e hL
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (hv.and hf)
  refine ⟨C,F,Y,hC,hF,?_⟩
  intro H hr τ δ D₁ N₁ hτ hδ hbudget D n b ℓ t u hLate hn hb hℓ ht X
    hX hceil j hj s U S B hne hs hz herr
  obtain ⟨hD,hu,hm',hm''⟩ := hLate
  have hd := hD.le
  have htu : t ≤ u := (Nat.le_mul_of_pos_left _ hd).trans hu
  have hp := dyadic_prime A.T A.bounds (Finset.Ico t (D*t))
  have hq := dyadic_prime A.T A.bounds (Finset.Ico u (D*u))
  have hd' : Disjoint (Finset.Ico t (D*t)) (Finset.Ico u (D*u)) :=
    Finset.disjoint_left.mpr fun _ hi hi' =>
      (Finset.mem_Ico.mp hi).2.not_ge (hu.trans (Finset.mem_Ico.mp hi').1)
  have hji (a : Fin 4) (i : ℕ) (hi : i ∈ s) : j a i < t := by
    have h := hj a i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    have h' := (Finset.mem_Ico.mp hi).2
    omega
  obtain ⟨w,M,hw,hmass,hM,hsmall⟩ := hbudget n b ℓ hn hb hℓ j hj
  have hc := one_le_normCeiling K (D*u)
  refine band_gram_choice s _ _ S U B w hC.le hδ.le zero_le_one hτ.le hp hq
    (fun _ _ _ p h => (H.bounds _ p h).1)
    (fun a i hi p h => A.before_range (D := D) (hji a i hi) p (A.subball H hr _ h))
    (fun a i hi p h => A.before_range (D := D) ((hji a i hi).trans_le htu) p (A.subball H hr _ h))
    hw (fun a i hi => by rw [one_mul]; exact (hmass a i hi).2.2) hM ?_ hne hs ?_ ?_ hsmall
  · intro a
    exact (hY _ (hX a)).2 hc (hceil a) _ _ hp hq
      (dyadic_injOn A.T A.inj A.bounds _) (dyadic_injOn A.T A.inj A.bounds _)
      (dyadic_ideal_disjoint A.T A.inj A.bounds _ _ hd') (A.range_ceiling (D := D) htu)
      (A.range_ceiling (D := D) (t := u) le_rfl) hm' hm''
  · intro a i hi Z hZ
    have hlast := ((hji a i hi).le.trans htu).trans (Nat.le_mul_of_pos_left _ hd)
    exact (hY _ (hX a)).1 hc ((pow_le_pow_right₀ hc (by decide : 2 ≤ 4)).trans (hceil a))
      (U a i) (fun p h => (H.bounds _ p h).1) (H.inj _) (H.le_normCeiling hlast)
      (hmass a i hi).1 (hmass a i hi).2.1 Z (hz a i hi Z hZ)
  · intro a i hi k hk hik Z hZ W hW
    obtain ⟨h₁,h₂,h₃⟩ := herr a i hi k hk hik Z hZ W hW
    refine (band_cross_bound (S a) (U a i) (U a k) Z W).trans ?_
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

set_option maxHeartbeats 1900000 in
theorem BallSupply.remove_bands (H : BallSupply K) (hr : H.r ≤ A.r)
    (e : Coordinates K) {L τ : ℝ} (hL : 1 < L) (hτ : 0 < τ) :
    ∃ D₀ N : ℕ, 1 < D₀ ∧ ∃ Y η : ℝ, 0 < η ∧
    ∀ D n b ℓ t u : ℕ, A.LateRanges D t u → N ≤ n → D₀*n ≤ b → 2*ℓ ≤ n → b ≤ t →
    ∀ X : Fin 4 → ℝ, (∀ a, Y ≤ X a) → (∀ a, normCeiling K (D*u)^4 ≤ X a) →
    ∀ j : Fin 4 → ℕ → ℕ, (∀ a, ∀ i ∈ Finset.Ico n b, j a i ∈ ({i,i-ℓ} : Finset ℕ)) →
    let s := Finset.Ico n b
    let U := H.bands j
    let S := fun a => annulus K L (X a)
    ∀ B : Fin 4 → ℕ → Set Test, (∀ a i, (B a i).Nonempty) →
    (∀ a, ∀ i ∈ s, ∀ Z ∈ B a i, ∀ x ∉ S a, Z x = 0) →
    (∀ a, ∀ i ∈ s, ∀ Z ∈ B a i, ∀ x, ‖Z x‖ ≤ 1) →
    CrossDiscrepancy S U s B η →
    ∃ i ∈ s, ∀ a, ∀ Z ∈ B a i,
      |bandLoss (dyadicRange A.T D t) (dyadicRange A.T D u) (U a i) Z| ≤ τ := by
  obtain ⟨C,F,Y,hC,hF,h⟩ := A.removal_constants e hL
  obtain ⟨D₁,N₁,hD₁,δ,hδ,hbudget⟩ := H.band_budget hC hF hτ
  exact ⟨D₁,N₁,hD₁,Y,δ/3,by positivity,h H hr hτ hδ hbudget⟩

end SarnakK.Hecke
