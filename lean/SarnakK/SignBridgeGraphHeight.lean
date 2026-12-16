module

public import SarnakK.SignBridgeGraphDeletion
public import SarnakK.SignBridgeGraphWords
public import SarnakK.SignBridgeGraphWindows

/-!
# From a common family of polynomial orbits to a dense labelled graph
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev

/-- The code exponent is polynomial in the coefficient height. The side
is allowed to be much larger than this height. -/
def HeightCover (e : Coordinates K) (r s : ℕ) : Prop :=
  ∃ m n : ℕ, ∀ᶠ D : ℕ in atTop, ∀ h : ℕ, D^n ≤ h →
    ∀ {p : Presentation} {M : Realization p}, p.dim = r → NilSize M s D →
    ∀ k : ℕ, k ≤ D →
      HasSignedCover (cutWords e (modelWords e p s D) k h) h (D^m) ((D:ℝ)^6)⁻¹

set_option maxHeartbeats 1700000 in
theorem height_graph {A : BallSupply K} (hA : ThinBall A) {e : Coordinates K}
    {a b J : ℕ} (ha : 0 < a) (hb : 1 < b) (hJ : 0 < J)
    {L β c : ℝ} (hL : 1 < L) (hβ : 0 < β) (hc : 0 < c) (B : ℕ) (C₀ : ℝ)
    {r s : ℕ} (hcover : HeightCover e r s) :
    ∃ R C : ℝ, ∃ N n : ℕ, 0 < n ∧ C₀*R < N ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
      ∀ {p : Presentation} {M : Realization p}, p.dim = r → NilSize M s D →
      ∀ {ι : Type} [Fintype ι] {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)} {k : ℕ},
      k ≤ D → CutWindows e x I L X H β c k →
      ∀ {ψ : ι → 𝓞 K → ℂ} {F : ι → Space p.dim → ℂ} {g : ι → 𝓞 K → Space p.dim},
      WindowPeriod ψ D → (∀ j, p.chart.Observable p.L (F j)) →
      (∀ j, LatticeTrajectory e s (g j)) →
      X^dK/(D:ℝ) ≤ windowTotal I L X (markedSignal A P J u) ψ (fun j => F j ∘ g j) →
      0 < C ∧ SlideGeometry e R N ∧ 2^i ≤ (A.T (2^u)).card ∧
      ∃ Z : Finset (𝓞 K), ∃ idx : ↥Z → ι, Function.Injective idx ∧
        (∀ z, z.val = x (idx z) + centredOffset e (β*H)) ∧
        ∃ E, Rich Z (A.T (2^u)) E (fun z => piece I ψ (fun j => F j ∘ g j) (idx z))
          (enlargement β*H) (2^u) N (2*L) X R C ((D:ℝ)^5)⁻¹ := by
  obtain ⟨m,n,hcov⟩ := hcover
  obtain ⟨R,C,M₀,N,hN,hgap,hr⟩ := make_ready hA e hL hβ ha hb B J C₀
  obtain ⟨w,hdel⟩ := height_deletion A e ha hb hJ hL B m
  obtain ⟨T,_,h⟩ := rich_of_windows e hc hβ.le hN
  have ht := eventually_indices ha hb B J (eventually_ge_atTop (0:ℕ)) (many_secondary A)
    (hcov.and (eventually_gt_atTop T))
  refine ⟨R,C,N,n+w+5,by omega,hgap,?_⟩
  filter_upwards [hr,hdel,ht,Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (1:ℝ))] with X h₁ h₂ h₃ hx
  intro i u H hw hgrid P hp hm D hD hn p M hdim hsize ι inst x I k hk W ψ F g hψ hF hg htotal
  have hd : 0 < D := by omega
  have hr' := h₁ hw P hp hm D hD ((Nat.pow_le_pow_right hd (by omega : 5 ≤ n+w+5)).trans hn)
  obtain ⟨_,hcard,hnet,hT⟩ := h₃ hw D hD
  have hnet' := hnet _ ((Nat.pow_le_pow_right hd (by omega : n ≤ n+w+5)).trans hn)
    hdim hsize k hk
  have hdel' := h₂ hw hgrid P hp hm D hD
    ((Nat.pow_le_pow_right hd (by omega : w ≤ n+w+5)).trans hn)
    hr' model_affine model_unit hnet'
  refine ⟨hr'.budget,hr'.geom,hcard i (two_primary_le hw hb hx),
    h hr' model_unit hdel' W (model_contains hψ hF hg) hd ?_ htotal⟩
  have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  field_simp
  exact_mod_cast hT

end SarnakK.PrimeTransfer.MarkGraph
