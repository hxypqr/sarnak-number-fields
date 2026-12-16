module

public import SarnakK.HeckeBridgeLines
public import SarnakK.MarkWaveMesh

/-!
# Unique polynomial extension in each filtration degree
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin dK
variable {p b : 𝓞 K} {d r : ℕ}

namespace Terms

theorem real_affine (e : Coordinates K) (a : 𝓞 K →+ ℝ) (c : ℝ) :
    (affineTerms e).Spans (fun n => c + a n) := by
  let w : Option J → ℝ
    | none => c
    | some j => a (timeBasis e j)
  refine ⟨w,?_⟩
  funext x
  rw [PrimeTransfer.MarkWave.linear_coords e a x]
  simp only [eval,affineTerms,Fintype.sum_option,w,Int.cast_one,mul_one]
  exact congrArg (c + ·) (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

theorem affine_inverse (e : Coordinates K) (hp : p ≠ 0) (b : 𝓞 K) (i : (affineTerms e).index) :
    ∃ g, (affineTerms e).Spans g ∧ ∀ t, g (b+p*t) = ((affineTerms e).value i t:ℝ) := by
  rcases i with _|j
  · exact ⟨_,real_affine e 0 1,fun _ => by simp [affineTerms]⟩
  let A := timeMulEquiv e hp
  let a : 𝓞 K →+ ℝ := {
    toFun n := A.symm (rawTime e n) j
    map_zero' := by simp
    map_add' := by simp }
  refine ⟨_,real_affine e a (-a b),?_⟩
  intro t
  rw [map_add,neg_add_cancel_left]
  change A.symm (rawTime e (p*t)) j = rawTime e t j
  rw [← timeMul_raw]
  exact congrFun (A.symm_apply_apply (rawTime e t)) j

theorem term_inverse (e : Coordinates K) (hp : p ≠ 0) (b : 𝓞 K) (d : ℕ)
    (i : (monomials e d).index) :
    ∃ g, (monomials e d).Spans g ∧ ∀ t, g (b+p*t) = ((monomials e d).value i t:ℝ) := by
  induction d with
  | zero => exact ⟨_,spans_const e 1,fun _ => by simp [monomials,powers,constant]⟩
  | succ d ih =>
    obtain ⟨j,k⟩ := i
    obtain ⟨g,hg,h₁⟩ := ih j
    obtain ⟨w,hw,h₂⟩ := affine_inverse e hp b k
    refine ⟨_,hg.mul hw,fun t => ?_⟩
    rw [h₁,h₂]
    simp only [monomials,powers,product,Int.cast_mul]

theorem Spans.extend {f : 𝓞 K → ℝ} (hf : (monomials e d).Spans f)
    (hp : p ≠ 0) (b : 𝓞 K) :
    ∃ g, (monomials e d).Spans g ∧ ∀ t, g (b+p*t) = f t := by
  obtain ⟨a,rfl⟩ := hf
  choose w hw h using term_inverse e hp b d
  exact ⟨_,(monomials e d).linear_combination a w hw,fun t => by simp only [h,eval]⟩

theorem Spans.extend_unique {f : 𝓞 K → ℝ} (hf : (monomials e d).Spans f)
    (hp : p ≠ 0) (b : 𝓞 K) :
    ∃! g, (monomials e d).Spans g ∧ ∀ t, g (b+p*t) = f t := by
  obtain ⟨g,hg,h⟩ := hf.extend hp b
  exact ⟨g,⟨hg,h⟩,fun w hw => AlongLines.unique hw.1.along hg.along hp
    (b := b) (fun t => (hw.2 t).trans (h t).symm)⟩

end Terms
end SarnakK.Malcev
