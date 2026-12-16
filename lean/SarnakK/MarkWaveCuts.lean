module

public import SarnakK.MarkWaveDetect

/-!
# Directional tests for the actual cut dictionaries

An affine change of variable recovers each global restriction as
one atom on the quotient coordinates. The length and number of
cuts stay fixed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {P : Finset (𝓞 K)} {k N : ℕ} {t : ℝ}

theorem slice_recover (d : ↥P) (r : PrimeAlphabet P d) (v : Slice (cubeClasses e P N) d r) :
    rowOrigin (cubePoints e N) d.val r + d.val * sliceShift P (cubePoints e N) d r v =
      v.val.val := by
  let z := cubePoints e N
  have hv : latticeClass d.val (z v.val) = r := v.property
  obtain ⟨w,he,hw⟩ := rowOrigin_exists z d.val r hv
  have hd : d.val ∣ z v.val - z w :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hv.trans hw.symm))
  change rowOrigin z d.val r + d.val * rowDisplacement z d.val r v.val = z v.val
  rw [rowDisplacement,he,quotient,dite_eq_left hd,← Classical.choose_spec hd]
  abel

theorem cut_restricts (hs : AffineStable S) :
    Restricts (cubeClasses e P N) (cutRows e S k P N) (cutWords e S k N) := by
  rintro d r b ⟨f,hf,hb⟩
  refine .atom ⟨_,(hf.precompose hs d.val (rowOrigin (cubePoints e N) d.val r)).neg hs,?_⟩
  funext v
  simp only [sliceWord,hb,Function.comp_apply,Pi.neg_apply,neg_neg,slice_recover]

theorem cut_rows_unit (hs : ∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1) :
    ∀ d r, ∀ f ∈ cutRows e S k P N d r, unit f := by
  rintro d r _ ⟨f,⟨g,hg,u,hu⟩,rfl⟩ v
  rw [Function.comp_apply,hu]
  split
  · exact hs g hg _
  · simp

def CutTests (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k : ℕ)
    (P : Finset (𝓞 K)) (N : ℕ) (t : ℝ) : Prop :=
  ∃ hR : ∀ d, Fintype (PrimeAlphabet P d),
    letI := hR
    ∃ τ : ℝ, 0 < τ ∧ ∃ W : Set (↥(cube e N) → ℂ),
      Probe (cubeClasses e P N) (fun d => primeWeight P d.val) (cutRows e S k P N) W t τ ∧
      LiftTest (cubeClasses e P N) (fun d => primeWeight P d.val)
        (cutRows e S k P N) (cutWords e S k N) W τ

theorem CutTests.fit (h : CutTests e S k P N t) (m : CutModel e S)
    (hn : 0 < N) (ht : 0 ≤ t) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    CutApproximation e S k k P N t := by
  obtain ⟨hR,τ,hτ,W,hw,hl⟩ := h
  let _ : ∀ d, Fintype (PrimeAlphabet P d) := hR
  have : Nonempty ↥(cube e N) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_cube]
    positivity)
  refine directional hw hl (cut_restricts m.affine) ht hτ
    (fun d => primeWeight_nonneg P d.val) ?_ (cut_rows_unit m.unit) (cutWords_unit m.unit)
  rw [Finset.sum_coe_sort P (primeWeight P)]
  exact primeWeight_sum hne hp

end SarnakK.PrimeTransfer.MarkWave
