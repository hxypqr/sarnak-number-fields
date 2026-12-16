module

public import SarnakK.SignBridgeSample
public import SarnakK.RaisingBridgeFrame

/-!
# Lifting the actual aligned annular words

The sample construction used for the sign descent may take the
same tables, net and one-cube approximation as the raising argument.
The upper window is arbitrary once its atoms have been fixed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {h N m : ℕ} {P : Finset (𝓞 K)}
    [∀ d, Fintype (PrimeAlphabet P d)]
    {L L' Y C C' δ δ' M A D Z : ℝ}
    (G : AnnulusGrid e L Y h C δ) (G' : AnnulusGrid e L' Y N C' δ')
    {U : Set (↥(cube e h) → ℂ)} {B : Set (↥(cube e N) → ℂ)}
    {a H R w t ε ρ η θ B₀ : ℝ} {T : Type} [Fintype T]

set_option maxHeartbeats 2200000 in
theorem samples_of_frame (F : AnnularFrame (P:=P) G G' M A D Z)
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hM : 0 ≤ M) (hZ : 0 < Z) (hw : 0 ≤ w)
    (hweight : ∀ d : ↥P, primeWeight P d.val ≤ w) (hθ : 0 < θ)
    (net : SignedCover U T ρ) (hu : ∀ b ∈ U, ∀ v, ‖b v‖ ≤ 1)
    (hb : ∀ v, ∃ b ∈ B, b v ≠ 0)
    (ha : 0 < a) (ha' : a ≤ H) (hH : H ≤ B₀)
    (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B₀)
    (hm : 0 < m) (he : 0 < η) (he' : η ≤ 4) (hρ : 0 ≤ ρ)
    (hlen : 32 * Real.log (4 * (cube e h).card) ≤ (m : ℝ) * η^2)
    (hr : (a * (ρ + 2*η) * R)^2 ≤ ε^2)
    (hpieces : ((tiles e (M+1)).card : ℝ) * a ≤ H)
    (hapx : RowApproximation e P M G.side U B t)
    (ht : (1+δ') * gridScale K L' Y * (H^2 * t) ≤ ε^2)
    (hbudget : samplingBudget (gridScale K L' Y) δ' B₀ H R A D Z w θ
      (∑ d : ↥P, primeWeight P d.val * tableCost e h M (Fin m → T) d) P.card ε)
    (W : AtomWindow (G'.words B) R)
    {X : 𝓞 K → ℂ} (hX : WaveCost (G.words U) a X) :
    HasSample P (G.words U) W X a H ε := by
  let _ : Nonempty ↥(cube e h) := ⟨⟨position e h 0,tile_position e G.side 0⟩⟩
  let _ : Nonempty ↥(cube e N) := ⟨⟨position e N 0,tile_position e G'.side 0⟩⟩
  have hs (j v) : G.toGrid.site j v = 0 + h • j.val + v.val := by
    rw [zero_add,nsmul_eq_mul]
    rfl
  obtain ⟨E,hsample⟩ := waveSample_of_tables e G.side 0
    (fun x : GridSet K L' Y => (N : 𝓞 K)*x.val)
    (cubePoints e N) (fun x => gridProb x) G'.prob_pos G'.prob_sum hne hp
    G.toGrid G'.toGrid W (Set.Subset.refl _) hb hM hs (fun _ _ => rfl)
    F.diameter F.push F.counts hZ F.density hw hweight hθ net hu ha ha' hH hB hm he he'
    hρ hlen hr (rowAtoms e P M G.side N U)
    (fun _ _ v j b hu => .atom ⟨v,j,b,hu,rfl⟩) zero_le_one
    (by rwa [one_mul]) hapx ht hbudget hX
  exact ⟨_,_,_,inferInstance,inferInstance,inferInstance,E,hsample⟩

end SarnakK.WeightedDescent.Harmonic
