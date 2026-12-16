module

public import SarnakK.RealizeKPairEdge
public import SarnakK.SignBridgeHorizontal

/-!
# Scalar horizontal approximation on a positive parameter cube
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def OnCube (e : Coordinates K) (L r B : ℕ) (f : 𝓞 K → ℝ) : Prop :=
  ∃ (d : ℕ) (P : MvPolynomial (Fin dK) ℤ), 0 < d ∧ d ≤ B ∧ P.totalDegree ≤ r ∧
    ∀ t ∈ cube e L, |d * f (firstPoint e + t) -
      eval₂Hom (Int.castRingHom ℝ) (rawTime e (firstPoint e + t)) P| ≤ B

theorem OnCube.mono {e : Coordinates K} {L r r' B B' : ℕ} {f : 𝓞 K → ℝ}
    (h : OnCube e L r B f) (hr : r ≤ r') (hb : B ≤ B') : OnCube e L r' B' f := by
  obtain ⟨d,P,hd,hd',hp,h⟩ := h
  exact ⟨d,P,hd,hd'.trans hb,hp.trans hr,fun t ht => (h t ht).trans (Nat.cast_le.mpr hb)⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
