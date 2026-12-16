module

public import SarnakK.MixedKRigid

/-!
# Building the input book for simultaneous lifting

After horizontal rigidity the right coordinates have precisely the
form required by a lifting book. The zero extension off the retained
vertices keeps all ambient coefficient bounds.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw MarkGraph TwoStep Flatten

variable {e : Coordinates K} {r b s : ℕ} {Z P S : Finset (𝓞 K)} {G : Arcs Z P}
  {A : Stage e r} {B H D T : ℝ}
  {Q : 𝓞 K → (Fin (Module.finrank ℚ K) → ℝ) → Fin r → ℝ}
  {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

set_option maxHeartbeats 1600000 in
theorem mixed_local_book (e : Coordinates K) (P : BallSupply K)
    {L R X C θ : ℝ} {u N h : ℕ} {E G : Arcs Z (P.T (2^u))}
    {F : ↥Z → 𝓞 K → ℂ}
    (hL : 0 < L) (hX : 0 < X) (hR : 0 < R) (hh : 0 < h)
    (rich : Rich Z (P.T (2^u)) E F h (2^u) N L X R C θ)
    (hG : G ⊆ E) (hT : 16*L*R ≤ X/h) (hU : chartCover e L ≤ X/h)
    {A : Stage e r} {V₀ : Fin r → J → ℝ}
    (hh' : A.h = (h:ℝ)) (hs : s+s ≤ A.d) (hM : A.M = 1) (hB : 1 ≤ B)
    (hrow : RowChart A V₀ S (X/h) (16*L*R+chartCover e L) D)
    (hend : Ends G (fun x => x.val ∈ S))
    (hr : ∀ q ∈ P.T (2^u), ‖timeMul e q‖ * gridWidth s (2*D+B+1) ≤ h)
    (hraw : RawBook A G s 1 B) :
    ∃ W : EdgeBook e r Z (P.T (2^u)), LocalBook W A G B := by
  have h (a) (ha : a ∈ G) :
      ∃ (E₀ : (J → ℝ) → (Fin r → ℝ) × ℝ) (c : Fin r → ℤ) (p : MvPolynomial J ℤ),
        p.totalDegree ≤ A.d ∧
        Compares A.law.B
          (A.g a.1.1.val ∘ timeMul e a.1.2.val) (A.g a.2.1.val ∘ timeMul e a.2.2.val)
          E₀ (right (ColourMatrix.column c) (intEval p)) ∧
        Small (A.window a.1.1.val a.1.2.val) B E₀ := by
    obtain ⟨E₀,R₀,hcmp,hE,hR₀⟩ := hraw a ha
    rw [show amplify 1 ∘ R₀ = R₀ from funext (fun t => amplify_one _)] at hR₀
    obtain ⟨c,hc⟩ := horizontal_constant e P hL hX hR hh rich hG hT hU hh' hrow
      ha (hend a ha).1 (hend a ha).2 (hr _ a.1.2.property) hcmp hE hR₀
    obtain ⟨p,hp,he⟩ := hR₀.2
    refine ⟨E₀,c,p,hp.trans hs,?_,hE⟩
    have h' : R₀ = right (ColourMatrix.column c) (intEval p) :=
      funext fun t => Prod.ext (hc t) (he t)
    rwa [← h']
  choose! E₀ c p hd he hsmall using h
  exact ⟨⟨E₀,c,p⟩,hM,hB,hd,he,hsmall⟩

def restrictStage (A : Stage e r) (S : Finset (𝓞 K)) : Stage e r :=
  { A with g := fun x => if x ∈ S then A.g x else 0 }

def restrictPoly (z : 𝓞 K → MvPolynomial J ℝ) (S : Finset (𝓞 K)) :=
  fun x => if x ∈ S then z x else 0

theorem restrictStage_model (hm : Model A S z H) (Z : Finset (𝓞 K)) :
    Model (restrictStage A S) Z (restrictPoly z S) H := by
  refine ⟨hm.nonneg,?_,?_⟩
  · intro x _
    by_cases hx : x ∈ S
    · simpa only [restrictStage,restrictPoly,ite_eq_left hx] using hm.central x hx
    simp [restrictStage,restrictPoly,hx]
  intro x _ i
  by_cases hx : x ∈ S
  · simpa only [restrictStage,ite_eq_left hx] using hm.horizontal x hx i
  refine ⟨0,by simp,fun m => ?_,?_⟩
  · simpa using hm.nonneg
  simp [restrictStage,hx]

theorem restrictStage_book {W : EdgeBook e r Z P} (hb : LocalBook W A G B)
    (hend : Ends G (fun x => x.val ∈ S)) :
    LocalBook W (restrictStage A S) G B := by
  refine ⟨hb.initial,hb.one,hb.degree,?_,hb.small⟩
  intro a ha
  simpa only [restrictStage,ite_eq_left (hend a ha).1,ite_eq_left (hend a ha).2] using hb.compare a ha

theorem restrictStage_row {V₀ : Fin r → J → ℝ}
    (h : RowChart A V₀ S T H D) :
    RowChart (restrictStage A S) V₀ S T H D := by
  intro x hx u hu
  simpa only [restrictStage,ite_eq_left hx] using h x hx u hu

end SarnakK.PrimeTransfer.ArchPeriod
