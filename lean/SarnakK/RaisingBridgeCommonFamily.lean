module

public import SarnakK.RaisingBridgeNilEndpoint

/-!
# Polynomial tests with a common integral group law

The family may use a different orbit and observable at every
window. The model, metric coordinates and lattice are shared.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

def CommonNilFamily (e : Coordinates K) (f : 𝓞 K → ℂ) (L X H β c : ℝ) (r s D : ℕ) : Prop :=
  ∃ (p : Presentation) (M : Realization p), p.dim = r ∧ NilSize M s D ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H β c k ∧
    ∃ (ψ : ι → 𝓞 K → ℂ) (F : ι → Space p.dim → ℂ) (g : ι → 𝓞 K → Space p.dim),
      WindowPeriod ψ D ∧ (∀ j, p.chart.Observable p.L (F j)) ∧
      (∀ j, LatticeTrajectory e s (g j)) ∧
      X^dK/(D:ℝ) ≤ windowTotal I L X f ψ (fun j => F j ∘ g j)

def CommonNilReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ N M R : ℕ, 0 < N ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^N ≤ 2^i →
        CommonNilFamily e (markedSignal A P J u) L X H β c (r+1) s D →
        ArchWitness e (markedSignal A P J u) L X H β c (D^M) R ∨
        NilFamily e (markedSignal A P J u) L X H β c r M (D^M)

omit [NumberField K] in
theorem WindowPeriod.raise {ι : Type} {ψ : ι → 𝓞 K → ℂ} {E : ℕ}
    (hp : WindowPeriod ψ D) (he : D ≤ E) : WindowPeriod ψ E := by
  intro i
  obtain ⟨h,d,hd,hd',h'⟩ := hp i
  exact ⟨h,d,hd,hd'.trans he,h'⟩

theorem NilFamily.mono {r r' s s' E : ℕ} {H : ℝ} {f : 𝓞 K → ℂ}
    (h : NilFamily e f L X H β c r s D) (hx : 0 ≤ X)
    (hr : r ≤ r') (hs : s ≤ s') (hd : 0 < D) (he : D ≤ E) :
    NilFamily e f L X H β c r' s' E := by
  obtain ⟨ι,inst,x,I,k,hk,w,ψ,g,hp,hg,hcorr⟩ := h
  exact ⟨ι,inst,x,I,k,hk.trans he,w,ψ,g,hp.raise he,fun j => (hg j).mono hr hs he,
    (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hd)
      (Nat.cast_le.mpr he)).trans hcorr⟩

theorem ArchWitness.raise {E : ℕ} {H : ℝ} {f : 𝓞 K → ℂ}
    (h : ArchWitness e f L X H β c D R) (hx : 0 ≤ X) (hH : 0 ≤ H)
    (hd : 0 < D) (he : D ≤ E) :
    ArchWitness e f L X H β c E R := by
  obtain ⟨ι,inst,x,I,k,hk,w,α,ψ,g,hα,hp,hg,hcorr⟩ := h
  refine ⟨ι,inst,x,I,k,hk.trans he,w,α,ψ,g,hα,hp.raise he,⟨hg.unit,?_⟩,
    (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hd)
      (Nat.cast_le.mpr he)).trans hcorr⟩
  intro j n hn y hy
  refine (hg.lip j n hn y hy).trans ?_
  gcongr

end SarnakK.PrimeTransfer
