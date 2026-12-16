module

public import SarnakK.RaisingBridgeFreezeDrop
public import SarnakK.RaisingBridgeLawDrop

/-!
# The common-group problem after excluding horizontal relations
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

def RegularCommonFamily (e : Coordinates K) (f : 𝓞 K → ℂ)
    (L X H β c : ℝ) (r s D t m E : ℕ) : Prop :=
  ∃ (p : Presentation) (M : Realization p), p.dim = r+1 ∧ NilSize M s D ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H β c k ∧
    ∃ (ψ : ι → 𝓞 K → ℂ) (F : ι → Space p.dim → ℂ) (g : ι → 𝓞 K → Space p.dim),
      WindowPeriod ψ D ∧ (∀ j, p.chart.Observable p.L (F j)) ∧
      (∀ j, LatticeTrajectory e s (g j)) ∧
      (∀ j, ∀ U : NormalLine M t E, Nonempty (KernelModel U r m (E^m)) →
        ¬HorizontalWindow U e (x j) (β*H) (g j)) ∧
      X^dK/(2*D) ≤ windowTotal I L X f ψ (fun j => F j ∘ g j)

variable {e : Coordinates K} {f : 𝓞 K → ℂ} {L X H β c : ℝ} {r s D t E : ℕ}

theorem CommonNilFamily.horizontal_or_regular (h : CommonNilFamily e f L X H β c (r+1) s D)
    (hx : 0 < X) (hd : 0 < D) (ht : s ≤ t) (he : 2*D ≤ E) (m : ℕ) :
    HorizontalFamily e f L X H β c r t E m (E^m) ∨
    RegularCommonFamily e f L X H β c r s D t m E := by
  obtain ⟨p,M,hp,hM,ι,inst,x,I,k,hk,w,ψ,F,g,hψ,hF,hg,hcorr⟩ := h
  let bad (j : ι) := ∃ U : NormalLine M t E, Nonempty (KernelModel U r m (E^m)) ∧
    HorizontalWindow U e (x j) (β*H) (g j)
  let key j := decide (bad j)
  let a (j : ι) := ‖∑ n ∈ (annulus K (2*L) X).filter (fun n => n ∈ I j),
    f n * ψ j n * F j (g j n)‖
  have hle : (Fintype.card Bool:ℝ) * (X^dK/(2*D)) ≤ ∑ j, a j := by
    rw [Fintype.card_bool,Nat.cast_ofNat,show 2*(X^dK/(2*D)) = X^dK/D by field_simp]
    exact hcorr
  obtain ⟨b,_,hb⟩ := select_weighted_colour key a (by positivity) hle
  let J := {j // key j = b}
  let φ : J → ι := Subtype.val
  have hw := w.restrict φ Subtype.val_injective
  have hψ' := hψ.restrict φ
  have ha : X^dK/(2*D) ≤ windowTotal (I ∘ φ) L X f (ψ ∘ φ) (fun j => F (φ j) ∘ g (φ j)) := hb
  cases b with
  | false =>
    right
    refine ⟨p,M,hp,hM,J,inferInstance,x ∘ φ,I ∘ φ,k,hk,hw,ψ ∘ φ,F ∘ φ,g ∘ φ,hψ',
      fun j => hF _,fun j => hg _,?_,ha⟩
    intro j U hV hu
    have hbad : ¬ bad j.val := of_decide_eq_false j.property
    exact hbad ⟨U,hV,hu⟩
  | true =>
    left
    have he' : D ≤ E := by omega
    refine ⟨p,M,hp,hM.mono ht he',J,inferInstance,x ∘ φ,I ∘ φ,k,hk.trans he',hw,
      ψ ∘ φ,F ∘ φ,g ∘ φ,hψ'.raise he',fun j => hF _,
      fun j i => ((hg (φ j)) i).raise ht,fun j => of_decide_eq_true j.property,?_⟩
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast he : (2:ℝ)*D ≤ E)).trans ha

end SarnakK.PrimeTransfer
