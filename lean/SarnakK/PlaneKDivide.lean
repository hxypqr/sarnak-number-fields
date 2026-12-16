module

public import SarnakK.PlaneKSize
public import SarnakK.PhaseKJets

/-!
# Undoing a common multiplier in scalar descent

A horizontal denominator q only multiplies the denominator of the
rational polynomial. All differential error estimates become smaller.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw MarkGraph Flatten MvPolynomial

theorem liftedJet_mul (e : Coordinates K) (z : 𝓞 K) (T : ℝ)
    (P : MvPolynomial J ℝ) (c : ℝ) (i : J) (n : ℕ) (α : Fin n → J) (u : J → ℝ) :
    liftedJet e z T (C c * P) i n α u = c * liftedJet e z T P i n α u := by
  have he : liftedPhase e z T (C c * P) =
      fun v => c * liftedPhase e z T P ((1:ℝ) • v) + 0 := by
    funext v
    rw [liftedPhase,liftedPhase,map_mul,eval_C,one_smul]
    ring
  rw [liftedJet,he,gradientJet_rescale (liftedPhase_smooth ..),one_pow,mul_one,one_smul]
  rfl

theorem divide_scalar_jets {Z P : Finset (𝓞 K)} {e : Coordinates K}
    {E G : Arcs Z P} {U R : ↥Z → MvPolynomial J ℝ}
    {X T Y A : ℝ} {D t d u₀ q m : ℕ} (hs : G ⊆ E)
    (hsize : ((D:ℝ)^t)⁻¹*Y*(P.card:ℝ)^2 ≤ (G.card:ℝ))
    (hD : 1 ≤ (D:ℝ)^t) (hA : A ≤ (D:ℝ)^t)
    (hq : 0 < q) (hm : 0 < m) (hden : m*q ≤ D^t)
    (hr : Ends G fun z => ∃ Q : MvPolynomial J ℤ, C (m:ℝ)*R z = realPoly Q)
    (h : let Ψ := fun z : ↥Z => liftedJet e z.val T (C (q:ℝ)*U z - R z)
         Matches G (logDisplacement T) Ψ d ((D:ℝ)^t) ∧
         (Ends G fun z => Level (Ψ z) (d+1) ((D:ℝ)^t) 1) ∧
         Ends G (fun z => ∀ j, |Ψ z j 0 Fin.elim0 0| ≤ X^u₀)) :
    ScalarJets e E U X T Y A D t d u₀ := by
  let r := fun z => C (q:ℝ)⁻¹ * R z
  let Ψ := fun z : ↥Z => liftedJet e z.val T (C (q:ℝ)*U z - R z)
  let Φ := fun z : ↥Z => liftedJet e z.val T (U z-r z)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq₀ : (q:ℝ) ≠ 0 := by positivity
  have he (z : ↥Z) (i : J) n α u : Ψ z i n α u = (q:ℝ) * Φ z i n α u := by
    have hc : C (q:ℝ)*(U z-r z) = C (q:ℝ)*U z - R z := by
      rw [mul_sub,show r z = C (q:ℝ)⁻¹ * R z from rfl,← mul_assoc,← map_mul,
        mul_inv_cancel₀ hq₀,map_one,one_mul]
    unfold Ψ Φ
    rw [← hc,liftedJet_mul]
  have hn (z : ↥Z) (i : J) n α u : |Φ z i n α u| ≤ |Ψ z i n α u| := by
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < (q:ℝ))]
    exact le_mul_of_one_le_left (abs_nonneg _) hq'
  have hrat (z : ↥Z) (hz : ∃ Q : MvPolynomial J ℤ, C (m:ℝ)*R z = realPoly Q) :
      ∃ (m' : ℕ) (Q : MvPolynomial J ℤ), 0 < m' ∧ m' ≤ D^t ∧ C (m':ℝ)*r z = realPoly Q := by
    obtain ⟨Q,hQ⟩ := hz
    refine ⟨m*q,Q,by positivity,hden,?_⟩
    unfold r
    rw [Nat.cast_mul,← mul_assoc,← map_mul,mul_assoc,mul_inv_cancel₀ hq₀,mul_one,hQ]
  obtain ⟨hmatch,htop,hfirst⟩ := h
  have hlev (z : ↥Z) (hz : Level (Ψ z) (d+1) ((D:ℝ)^t) 1) :
      Level (Φ z) (d+1) ((D:ℝ)^t) 1 :=
    fun i α u hu => (hn z i _ α u).trans (hz i α u hu)
  refine ⟨G,hs,hsize,r,(D:ℝ)^t,1,hA,le_rfl,zero_le_one,hD,
    fun a ha => ⟨hrat _ (hr _ ha).1,hrat _ (hr _ ha).2⟩,?_,
    fun a ha => ⟨hlev _ (htop _ ha).1,hlev _ (htop _ ha).2⟩,
    fun a ha => ⟨fun i => (hn ..).trans ((hfirst _ ha).1 i),
      fun i => (hn ..).trans ((hfirst _ ha).2 i)⟩⟩
  intro a ha
  refine ⟨(hmatch _ ha).1,?_⟩
  intro i n h' α
  have hh := (hmatch _ ha).2 i n h' α
  change |Ψ _ _ _ _ _ - Ψ _ _ _ _ _| ≤ _ at hh
  rw [he,he,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (q:ℝ))] at hh
  exact (le_mul_of_one_le_left (abs_nonneg _) hq').trans hh

end SarnakK.PrimeTransfer.ArchPeriod
