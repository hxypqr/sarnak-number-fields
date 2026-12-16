module

public import SarnakK.RaisingBridgeTableCost
public import SarnakK.RaisingBridgeAssemble

/-!
# The raising sample on two actual block grids

The lower input is any cost-bounded mixture of patched block atoms.
A finite net for individual atoms and the unit-cost directional
approximation property suffice for the two dictionary operations.
No rounded test, entropy partition or harmonic moment estimate is
assumed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)
    {h : ℕ} (hh : 0 < h) {T X V : Type}
    {P : Finset (𝓞 K)} {M H : ℝ}

variable [Fintype T] [Nonempty V] [Fintype X] [Fintype V] [∀ d, Fintype (PrimeAlphabet P d)]
    {J : Finset (𝓞 K)} (z₀ : 𝓞 K) (y : X → 𝓞 K) (z : V → 𝓞 K)
    (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (h₁ : ∑ x, μ x = 1)
    (hne : P.Nonempty) (hP : ∀ p ∈ P, Prime (Ideal.span {p}))
    {p : ↥J → ℝ} {s₀ δ₀ s δ : ℝ} (G₀ : HarmonicGrid K ↥(cube e h) p s₀ δ₀)
    (G : HarmonicGrid K V μ s δ)

variable {U : Set (↥(cube e h) → ℂ)} {B : Set (V → ℂ)}
    {Y : Set (𝓞 K → ℂ)} {A C L w θ t c a R ρ η B₀ ε : ℝ} {m : ℕ}

omit [Fintype X] [Nonempty V] in
theorem HarmonicGrid.active_sites (S : AtomWindow Y R)
    (hY : G.atoms (fun _ => B) ⊆ Y) (hb : ∀ v, ∃ b ∈ B, b v ≠ 0) (x : X) (v : V) :
    G.site x v ∈ S.sites := by
  obtain ⟨b,hb,hne⟩ := hb v
  refine (S.active _).mpr ⟨G.write (fun _ => b),hY ⟨_,fun _ => Or.inr (Or.inl hb),rfl⟩,?_⟩
  change G.read (G.write (fun _ => b)) x v ≠ 0
  rw [G.read_write]
  exact hne

set_option maxHeartbeats 1800000 in
include hμ h₁ hne hP in
theorem waveSample_of_tables
    (S : AtomWindow Y R) (hY : G.atoms (fun _ => B) ⊆ Y)
    (hb : ∀ v, ∃ b ∈ B, b v ≠ 0)
    (hM : 0 ≤ M) (hs₀ : ∀ j u, G₀.site j u = z₀ + h • j.val + u.val)
    (hs : ∀ x v, G.site x v = y x + z v)
    (hdisp : ∀ d : ↥P, ∀ v v', d.val ∣ z v - z v' →
      quotient d.val (z v - z v') ∈ centredBox e (M*h))
    (hcover : ∀ d : ↥P, ∀ j u, ∃ x v, G.site x v = d.val * G₀.site j u)
    (hc : BlockCounts (primeClasses P z) A C) (hL : 0 < L)
    (hdens : ProductDensity μ (fun d : ↥P => fun x => latticeClass d.val (-y x))
      (uniformResidue (PrimeAlphabet P)) L)
    (hw : 0 ≤ w) (hweight : ∀ d : ↥P, primeWeight P d.val ≤ w) (hθ : 0 < θ)
    (N : SignedCover U T ρ) (hu : ∀ f ∈ U, ∀ v, ‖f v‖ ≤ 1)
    (ha : 0 < a) (ha' : a ≤ H) (hH : H ≤ B₀)
    (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B₀)
    (hm : 0 < m) (he : 0 < η) (he' : η ≤ 4) (hρ : 0 ≤ ρ)
    (hlen : 32 * Real.log (4 * (cube e h).card) ≤ (m : ℝ) * η^2)
    (hr : (a * (ρ + 2*η) * R)^2 ≤ ε^2)
    (D : ∀ d r, Set (Slice (primeClasses P z) d r → ℂ))
    (hp : ∀ d r v (j : ↥(tiles e (M+1))), ∀ b ∈ U,
      WaveCost (D d r) c (tilePiece e hh (sliceShift P z d r) v j b))
    (hc' : 0 ≤ c) (hpieces : ((tiles e (M+1)).card : ℝ) * (c * a) ≤ H)
    (hapx : DirectionalApproximation (primeClasses P z) (fun d => primeWeight P d.val) D B t)
    (ht : (1+δ) * s * (H^2 * t) ≤ ε^2)
    (hbudget : samplingBudget s δ B₀ H R A C L w θ
      (∑ d : ↥P, primeWeight P d.val * tableCost e h M (Fin m → T) d) P.card ε)
    {F₀ : 𝓞 K → ℂ} (hF : WaveCost (G₀.atoms (fun _ => U)) a F₀) :
    let Λ := TableAlphabet e P h M (Fin m → T)
    ∃ E : LiftExperiment (PairIndex X (PrimeAlphabet P) Λ) (LabelIndex X (PrimeAlphabet P) Λ)
      (ResidueIndex X (PrimeAlphabet P)),
      Nonempty (WaveSample E P (G₀.atoms (fun _ => U)) S F₀ a H ε) := by
  let _ : Nonempty ↥(cube e h) := ⟨⟨position e h 0,tile_position e hh 0⟩⟩
  rw [← Fintype.card_coe] at hlen
  obtain ⟨b,hD,hD'⟩ := G₀.round N hu hm he he' hlen ha hρ hF
  let f : (Fin m → T) → ↥(cube e h) → ℂ := N.decode a
  have hf (j : Fin m → T) (u : ↥(cube e h)) : ‖f j u‖ ≤ H :=
    ((N.decode_cost ha.le hm j).unit_bound hu u).trans ha'
  have hH' := ha.trans_le ha'
  have hmodel := table_realization e hh b z₀ y z μ hμ h₁ hne hP G₀ G f hH'.le hf hM
    hs₀ hs hdisp hcover
  have hS := G.active_sites μ S hY hb
  refine hmodel.select_wave hP rfl hc hS hH'.le hH hB hD hD' hr
    (tableCost e h M (Fin m → T)) hL hdens hw hweight hθ
    (fun d => (table_entropy e hh d).le) hbudget ?_
  intro G' _
  refine gridFit_of_directional _ _ _ _ _ hmodel.weights hS hH' rfl D B hY ?_ hapx ht
  exact table_slice_cost e hh z f hH'.le hf D ha.le hc' (N.decode_cost ha.le hm) hp hpieces

end SarnakK.PrimeTransfer
