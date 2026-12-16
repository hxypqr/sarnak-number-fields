module

public import SarnakK.SignBridgeGraphExtract
public import SarnakK.SignBridgeGraphScreen
public import SarnakK.RaisingBridgeRealPath
public import SarnakK.RaisingBridgeCommonFamily

/-!
# A graph on real polynomial windows without small horizontal characters
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev

set_option maxHeartbeats 2200000 in
theorem ar_clean {A : BallSupply K} (hA : ThinBall A) {e : Coordinates K}
    {a b J : ℕ} (ha : 0 < a) (hb : 1 < b) (hJ : 0 < J)
    {L β c : ℝ} (hL : 1 < L) (hβ : 0 < β) (hc : 0 < c) (B : ℕ) (C₀ : ℝ)
    (r s t q : ℕ) :
    ∃ R C : ℝ, ∃ N n : ℕ, 0 < n ∧ C₀*R < N ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
      ∀ {p : Presentation} {M : Realization p}, p.dim = r → NilSize M s D →
      ∀ {ι : Type} [Fintype ι] {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)} {k : ℕ},
      k ≤ D → CutWindows e x I L X H β c k →
      ∀ {ψ : ι → 𝓞 K → ℂ} {F : ι → Space p.dim → ℂ} {g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ},
      WindowPeriod ψ D → (∀ j, p.chart.Observable p.L (F j)) →
      (∀ j i, (g j i).totalDegree ≤ s) →
      (∀ j, ∀ w : HorizontalForm M t (D^q), ∀ d : ℕ, 0 < d → d ≤ D^q →
        ¬ Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) d (D^q:ℕ)) →
      let f := fun j n => F j (coords (g j) (rawTime e n))
      X^dK/(2*D:ℝ) ≤ windowTotal I L X (markedSignal A P J u) ψ f →
      0 < C ∧ SlideGeometry e R N ∧ 2^i ≤ (A.T (2^u)).card ∧
      SieveRoom K (2*D) (screening r t q) (2^u) H (A.T (2^u)).card C ∧
      ∃ Z : Finset (𝓞 K), ∃ idx : ↥Z → ι, Function.Injective idx ∧
        (∀ z, z.val = x (idx z) + centredOffset e (β*H)) ∧
        ∃ E, Rich Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          (enlargement β*H) (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹ ∧
        Selectable Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          (enlargement β*H) (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹
          (fun a => FreeLabel e M t (D^q) (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val) := by
  obtain ⟨R,C,N,n,hn,hgap,h⟩ :=
    ar_graph (e := e) hA ha hb hJ hL hβ hc B C₀ r s (screening r t q)
  have hl := eventually_indices ha hb B J (eventually_ge_atTop (0:ℕ))
    (eventually_ge_atTop (0:ℕ)) ((eventually_ge_atTop 2).and (screenable e hβ r t q))
  refine ⟨R,C,N,2*n,by omega,hgap,?_⟩
  filter_upwards [h,hl] with X hx hl'
  intro i u H hw hgrid P hp hm D hD hpow p M hdim hM ι inst x I k hk W ψ F g hψ hF hg hno f ht
  obtain ⟨_,_,hd,hfree⟩ := hl' hw D hD
  have hdd : D ≤ 2*D := by omega
  have hn' : (2*D)^n ≤ 2^i := by
    rw [pow_mul] at hpow
    exact (Nat.pow_le_pow_left (by nlinarith only [hd] : 2*D ≤ D^2) n).trans hpow
  let y (j : ι) (v : 𝓞 K) := coords (g j) (rawTime e v)
  have hy (j : ι) : LatticeTrajectory e s (y j) :=
    latticeTrajectory_iff.mpr ⟨g j,hg j,fun _ => rfl⟩
  obtain ⟨hC,hgeom,hcard,hroom,Z,idx,hidx,he,E,hE⟩ := hx hw hgrid P hp hm (2*D)
    (hD.trans hdd) hn' hdim (hM.mono le_rfl hdd) (hk.trans hdd) W (hψ.raise hdd)
    hF hy (by rw [Nat.cast_mul,Nat.cast_ofNat]; exact ht)
  refine ⟨hC,hgeom,hcard,hroom,Z,idx,hidx,he,E,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat] at hE
    exact hE
  intro γ Y col hcol
  have hs := hfree M hdim hdd (Finset.Subset.refl (A.T (2^u))) hC hroom hE
    (fun z => x (idx z)) (fun z => g (idx z)) (fun z => hno (idx z)) Y col hcol
  rw [Nat.cast_mul,Nat.cast_ofNat] at hs
  exact hs

end SarnakK.PrimeTransfer.MarkGraph
