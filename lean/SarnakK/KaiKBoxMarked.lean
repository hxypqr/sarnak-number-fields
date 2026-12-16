module

public import SarnakK.KaiKBoxPull
public import SarnakK.KaiKBoxRestore
public import SarnakK.RealizeKPairCube

/-!
# Restoring the marked horizontal relation of a single prime label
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

open MarkWave MarkWave.Lifting MarkWave.NilPair

/-- Compare a horizontal polynomial throughout the pullback of the original
window. No inverse of the prime occurs in the polynomial denominator. -/
theorem marked_of_cube (e : Coordinates K) (s b c : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    ∀ᶠ D : ℕ in atTop, ∀ {A : Hecke.BallSupply K} {Q H l d : ℕ}
      {p m x : G} {f : V → ℝ}, 0 < Q → p ∈ A.T Q → D ≤ l →
      (H:ℝ)/Q ≤ (D:ℝ)^c*l → 0 < d → d ≤ D^2 →
      p*m-x ∈ centredBox e (β*H) →
      (∃ P : MvPolynomial J ℝ, P.totalDegree ≤ s ∧ ∀ y, f y = eval y P) →
      OnCube e l s (D^b) (fun n => f (rawTime e (Lifting.site (cubeOrigin e p m d) (p*d) n))) →
      ∃ q : ℕ, 0 < q ∧ q ≤ D^restorePower s b c ∧
        Horizontal.Marked e s f (Metric.closedBall (rawTime e x) (β*H)) q
          (D^restorePower s b c:ℕ) p := by
  filter_upwards [restore_cube e s b c, comparison_radius e c β hβ] with D hrestore hr
  intro A Q H l d p m x f hQ hp hl hH hd hd' hm hf hcube
  obtain ⟨P,hP,he⟩ := hf
  obtain ⟨N,R,hN,hN',hR,h⟩ := hcube
  have hb (t) (ht : t ∈ cube e l) :
      |(N:ℝ)*eval (rawTime e (m+d*t)) (timePull e p P) -
        eval₂Hom (Int.castRingHom ℝ) (rawTime e (firstPoint e+t)) R| ≤ ((D^b:ℕ):ℝ) := by
    rw [timePull_eval, timeMul_raw, ← he, ← site_cubeOrigin e p m t d]
    exact h t ht
  obtain ⟨q,hq,hq',U,hU,happrox⟩ := hrestore ((timePull_degree _ _ _).trans hP)
    hl hd hd' hN hN' hR hb
  refine ⟨q,hq,hq',U,hU,?_⟩
  intro y hy
  rw [Set.mem_preimage,Metric.mem_closedBall,dist_eq_norm] at hy
  have hm' : ‖timeMul e p (rawTime e m) - rawTime e x‖ ≤ β*H := by
    rw [timeMul_raw,← map_sub]
    exact (raw_centred e (by positivity) _).mp hm
  have hu := happrox y (hr (A := A) hQ hp hH hm' hy)
  rw [timePull_eval] at hu
  rw [Function.comp_apply,he,Nat.cast_pow]
  exact hu

end SarnakK.PrimeTransfer.MarkGraph
