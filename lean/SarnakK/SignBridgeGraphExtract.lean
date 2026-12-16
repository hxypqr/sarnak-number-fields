module

public import SarnakK.SignBridgeGraphSieve
public import SarnakK.SignBridgeGraphCover

/-!
# Graph extraction with polynomial room for horizontal deletion
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev

set_option maxHeartbeats 1700000 in
theorem ar_graph {A : BallSupply K} (hA : ThinBall A) {e : Coordinates K}
    {a b J : ℕ} (ha : 0 < a) (hb : 1 < b) (hJ : 0 < J)
    {L β c : ℝ} (hL : 1 < L) (hβ : 0 < β) (hc : 0 < c) (B : ℕ) (C₀ : ℝ)
    (r s m : ℕ) :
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
      SieveRoom K D m (2^u) H (A.T (2^u)).card C ∧
      ∃ Z : Finset (𝓞 K), ∃ idx : ↥Z → ι, Function.Injective idx ∧
        (∀ z, z.val = x (idx z) + centredOffset e (β*H)) ∧
        ∃ E, Rich Z (A.T (2^u)) E (fun z => piece I ψ (fun j => F j ∘ g j) (idx z))
          (enlargement β*H) (2^u) N (2*L) X R C ((D:ℝ)^5)⁻¹ := by
  obtain ⟨R,C,N,n,hn,hgap,h⟩ :=
    height_graph hA ha hb hJ hL hβ hc B C₀ (height_cover e r s)
  let l := n + (3+m*3) + (m+7)
  have hlim := eventually_indices ha hb B J (eventually_ge_atTop (0:ℕ))
    (eventually_ge_atTop (0:ℕ)) ((eventually_ge_atTop 16).and
      ((eventually_ge_atTop (10*dK)).and
        ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C))))
  refine ⟨R,C,N,l,by unfold l; omega,hgap,?_⟩
  filter_upwards [h,hlim] with X hx hl
  intro i u H hw hgrid P hp hm D hD hn' p M hdim hsize ι inst x I k hk W ψ F g hψ hF hg ht
  have hpow (j : ℕ) (hj : j ≤ l) := (Nat.pow_le_pow_right
    (by omega : 0 < D) hj).trans hn'
  obtain ⟨hC,hN,ht',he⟩ := hx hw hgrid P hp hm D (by exact hD)
    (hpow n (by unfold l; omega)) hdim hsize hk W hψ hF hg ht
  obtain ⟨_,_,hd,h₁,h₂⟩ := hl hw D hD
  have hq : (2:ℕ)^i ≤ 2^u := by
    have hp' : (2:ℝ)^i ≤ Real.log X :=
      (le_self_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) (by decide : 2 ≠ 0)).trans hw.small_upper
    exact_mod_cast hp'.trans ((le_self_pow₀
      ((one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))).trans hp') (by omega : b ≠ 0)).trans hw.large_lower)
  exact ⟨hC,hN,ht',sieve_room K hd h₂ h₁
    ((hpow (3+m*3) (by unfold l; omega)).trans hq) (by exact_mod_cast hw.side_lower)
    ((hpow (m+7) (by unfold l; omega)).trans ht'),he⟩

end SarnakK.PrimeTransfer.MarkGraph
