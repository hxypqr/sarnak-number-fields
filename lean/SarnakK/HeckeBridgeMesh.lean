module

public import SarnakK.HeckeBridgeSample

/-!
# Product records under variation of the harmonic weights
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped Classical ComplexConjugate

variable {Ω V J : Type}

def waveMesh (f : J → V → ℂ) (X : Ω → V → ℂ) (η : ℝ) : Prop :=
  ∀ x, ∃ j, ∀ v, ‖X x v - f j v‖ ≤ η

def pairRecord (f : J → V → ℂ) (j : J × J) (v : V) : ℂ :=
  f j.1 v * conj (f j.2 v)

theorem pairRecord_unit {f : J → V → ℂ} (hf : ∀ j v, ‖f j v‖ ≤ 1) :
    ∀ j v, ‖pairRecord f j v‖ ≤ 1 := by
  intro j v
  rw [pairRecord,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hf _ _)).trans (hf _ _)

theorem pair_close {x y u v : ℂ} {δ : ℝ}
    (hy : ‖y‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hx : ‖x-u‖ ≤ δ) (hv : ‖y-v‖ ≤ δ) :
    ‖x * conj y - u * conj v‖ ≤ 2*δ := by
  have he : x * conj y - u * conj v = (x-u) * conj y + u * conj (y-v) := by
    rw [map_sub]
    ring
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx
  · rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hv

theorem pair_mesh {f : J → V → ℂ} (hf : ∀ j v, ‖f j v‖ ≤ 1)
    {X Y : Ω → V → ℂ} (hx : ∀ x v, ‖X x v‖ ≤ 1) (hy : ∀ x v, ‖Y x v‖ ≤ 1)
    {δ η : ℝ} (hX : waveMesh f X δ) (hY : waveMesh f Y δ)
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (G : Ω → V → ℂ) (hG : ∀ x v, ‖G x v - (w x : ℂ)‖ ≤ w x * η) :
    weightedMesh w (pairRecord f) (fun x v => G x v * (X x v * conj (Y x v))) (η+2*δ) := by
  intro x
  obtain ⟨i,hi⟩ := hX x
  obtain ⟨j,hj⟩ := hY x
  refine ⟨(i,j),?_⟩
  intro v
  let a := X x v * conj (Y x v)
  let b := pairRecord f (i,j) v
  have ha : ‖a‖ ≤ 1 := by
    unfold a
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy _ _)).trans (hx _ _)
  have hab : ‖a-b‖ ≤ 2*δ := pair_close (hy _ _) (hf _ _) (hi v) (hj v)
  change ‖G x v * a - w x * b‖ ≤ _
  rw [show G x v * a - w x * b = (G x v - w x) * a + w x * (a-b) by ring,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans (hG _ _)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw x)]
    exact mul_le_mul_of_nonneg_left hab (hw x)

end SarnakK.RecordFit
