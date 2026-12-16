module

public import SarnakK.RaisingBridgeNilSlice

/-!
# A single group presentation on the significant top-dimensional part

All smaller dimensions occupy one color. In a top-dimensional color
choose the largest Lipschitz constant, and transfer every observable
by its exact coordinate identity.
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

set_option maxHeartbeats 1700000 in
theorem NilFamily.select_law {r s : ℕ} {f : 𝓞 K → ℂ} {H : ℝ}
    (h : NilFamily e f L X H β c (r+1) s D) (hx : 0 < X) (hD : 2 ≤ D) :
    let E := D^(lawExponent (r+1) s+2)
    NilFamily e f L X H β c r s E ∨ CommonNilFamily e f L X H β c (r+1) s E := by
  intro E
  have he : D ≤ E := Nat.le_self_pow (by omega) _
  obtain ⟨ι,inst,x,I,k,hk,w,ψ,g,hψ,hg,hcorr⟩ := h
  obtain ⟨key,hl,hh⟩ := nil_colours hg
  let a (j : ι) := ‖∑ n ∈ (annulus K (2*L) X).filter (fun n => n ∈ I j),
    f n * ψ j n * g j n‖
  have he' : 0 < E := lt_of_lt_of_le (by omega : 0 < D) he
  obtain ⟨t,hne,ht⟩ := select_weighted_colour key a (δ := X^dK/(E:ℝ)) (by positivity)
    ((law_budget (r+1) s hD hx dK).trans hcorr)
  let J := {j // key j = t}
  let j : J → ι := Subtype.val
  have hw := w.restrict j Subtype.val_injective
  have hp := (hψ.restrict j).raise he
  have hc : X^dK/(E:ℝ) ≤ windowTotal (I ∘ j) L X f (ψ ∘ j) (g ∘ j) := ht
  cases t with
  | none =>
    left
    exact ⟨J,inferInstance,x ∘ j,I ∘ j,k,hk.trans he,hw,ψ ∘ j,g ∘ j,hp,
      fun z => (hl z.val z.property).mono le_rfl le_rfl he,hc⟩
  | some t =>
    right
    choose p F y hcode hF hy hg' using fun z : J => hh t z.val z.property
    obtain ⟨o,_,ho⟩ := Finset.exists_max_image Finset.univ (fun z => (p z).L)
      (Finset.univ_nonempty (α := J))
    refine ⟨(p o).pres,(p o).M,rfl,(p o).size.mono le_rfl he,
      J,inferInstance,x ∘ j,I ∘ j,k,hk.trans he,hw,ψ ∘ j,F,y,hp,?_,hy,?_⟩
    · intro z
      exact FixedLaw.transfer ((hcode z).trans (hcode o).symm)
        (ho z (Finset.mem_univ z)) (hF z)
    have hgg : g ∘ j = fun z => F z ∘ y z := funext hg'
    rw [hgg] at hc
    exact hc

end SarnakK.PrimeTransfer
