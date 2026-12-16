module

public import SarnakK.KaiKBoxMarked
public import SarnakK.SignBridgeGraphScreen
public import SarnakK.RealizeKPairClass

/-!
# Eliminating projection obstructions at screened labels
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

open Malcev MarkWave MarkWave.Lifting MarkWave.NilPair

def freeDegree (s : ℕ) := max s (s*(s*s))

def freePower (r s b : ℕ) := max (projectionPower r s b)
  (restorePower (s*(s*s)) (edgePower r s b) 11)

private theorem free_contradiction {e : Coordinates K} {P : Presentation} {M : Realization P}
    {s t D E k b a : ℕ} {x p : G} {H : ℝ} {g : Fin P.dim → MvPolynomial J ℝ}
    (hf : FreeLabel e M t D x H g p) (hs : s ≤ t) (hE : E ≤ D)
    (hk : k ≤ t) (hb : b ≤ D) (w : HorizontalForm M s E)
    (ha : 0 < a) (ha' : a ≤ b)
    (hm : Horizontal.Marked e k (fun y => w.value (M.law.coord.symm (coords g y)))
      (Metric.closedBall (rawTime e x) H) a b p) : False := by
  let u : HorizontalForm M t D :=
    ⟨w.P,w.degree.trans hs,fun m => (w.height m).trans hE,w.nz,w.add⟩
  apply hf u a ha (ha'.trans hb)
  obtain ⟨R,hR,h⟩ := hm
  exact ⟨R,hR.trans hk,fun y hy => (h y hy).trans (Nat.cast_le.mpr hb)⟩

/-- A bounded horizontal projection on the positive parameter cube
contradicts freedom of the corresponding prime label. -/
theorem FreeLabel.not_bad (e : Coordinates K) (r s b : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    ∀ᶠ D : ℕ in atTop, ∀ {A : Hecke.BallSupply K} {Q H l d t u : ℕ}
      {p m x : G} {P : Presentation} {M : Realization P}
      {g : Fin P.dim → MvPolynomial J ℝ} (hM : NilSize M s D),
      P.dim = r → (∀ i, (g i).totalDegree ≤ s) → freeDegree s ≤ t → freePower r s b ≤ u →
      0 < Q → p ∈ A.T Q → D ≤ l → (H:ℝ)/Q ≤ (D:ℝ)^11*l →
      0 < d → d ≤ D^2 → p*m-x ∈ centredBox e (β*H) →
      FreeLabel e M t (D^u) x (β*H) g p →
      ¬ BadProjection e hM b l (fun n => orbit e M g (Lifting.site (cubeOrigin e p m d) (p*d) n)) := by
  filter_upwards [marked_of_cube e (s*(s*s)) (edgePower r s b) 11 β hβ,
    eventually_gt_atTop 0] with D h hD
  intro A Q H l d t u p m x P M g hM hP hg ht hu hQ hp hl hH hd hd' hm hf hbad
  obtain ⟨w,hw⟩ := hbad
  have hss : s*s ≤ s*(s*s) := by
    by_cases h₀ : s = 0
    · simp [h₀]
    · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h₀)
  obtain ⟨R,hR,he⟩ := value_polynomial w hg
  have hr : R.totalDegree ≤ s*(s*s) := hR.trans hss
  subst r
  obtain ⟨a,ha,ha',hmark⟩ := h (A := A) (f := fun y => w.value (M.law.coord.symm (coords g y)))
    hQ hp hl hH hd hd' hm ⟨R,hr,he⟩ hw
  exact free_contradiction hf ((le_max_left _ _).trans ht)
    (Nat.pow_le_pow_right hD ((le_max_left _ _).trans hu))
    ((le_max_right _ _).trans ht)
    (Nat.pow_le_pow_right hD ((le_max_right _ _).trans hu)) w ha ha' hmark

end SarnakK.PrimeTransfer.MarkGraph
