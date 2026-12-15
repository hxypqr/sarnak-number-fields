module

public import Mathlib

/-!
# Extending record tests from a common good event

The extra constant candidate B both caps the infimum and covers the
empty good event. For each record the extension has the original
Lipschitz constant. The error from the exceptional set is paid only
twice, even when the chosen record depends on the entire sample.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordExtension

open scoped BigOperators Classical

variable {Ω R : Type*}

/-- A real-valued pseudometric, allowing a weighted Hamming distance
on the original sample type without changing its typeclass instances. -/
structure Distance (d : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- The capped McShane extension of one record test. -/
def extend (G : Set Ω) (d : Ω → Ω → ℝ) (L B : ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  sInf {b : ℝ | b = B ∨ ∃ z ∈ G, f z + L * d x z = b}

theorem extend_spec (G : Set Ω) (d : Ω → Ω → ℝ) (L B : ℝ) (f : Ω → ℝ)
    (hd : Distance d) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hb : ∀ x ∈ G, |f x| ≤ B)
    (hl : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ L * d x y) :
    (∀ x, |extend G d L B f x| ≤ B) ∧
    (∀ x ∈ G, extend G d L B f x = f x) ∧
    (∀ x y, |extend G d L B f x - extend G d L B f y| ≤ L * d x y) := by
  let S (x : Ω) := {b : ℝ | b = B ∨ ∃ z ∈ G, f z + L * d x z = b}
  let g := extend G d L B f
  have htop (x : Ω) : B ∈ S x := Or.inl rfl
  have hne (x : Ω) : (S x).Nonempty := ⟨B, htop x⟩
  have hlo (x : Ω) : ∀ b ∈ S x, -B ≤ b := by
    intro b hb'
    change b = B ∨ ∃ z ∈ G, f z + L * d x z = b at hb'
    rcases hb' with rfl | ⟨z, hz, rfl⟩
    · linarith only [hB]
    · exact (abs_le.mp (hb z hz)).1.trans (le_add_of_nonneg_right
        (mul_nonneg hL (hd.nonneg x z)))
  have hbd (x : Ω) : BddBelow (S x) := by
    refine ⟨-B, ?_⟩
    intro b hb'
    exact hlo x b hb'
  have hup (x : Ω) : g x ≤ B := csInf_le (hbd x) (htop x)
  have hcone (x z : Ω) (hz : z ∈ G) : g x ≤ f z + L * d x z :=
    csInf_le (hbd x) (show f z + L * d x z ∈ S x from Or.inr ⟨z, hz, rfl⟩)
  refine ⟨fun x => abs_le.mpr ⟨le_csInf (hne x) (hlo x), hup x⟩, ?_, ?_⟩
  · intro x hx
    apply le_antisymm
    · simpa only [hd.refl x, mul_zero, add_zero] using hcone x x hx
    · refine le_csInf (hne x) ?_
      intro b hb'
      change b = B ∨ ∃ z ∈ G, f z + L * d x z = b at hb'
      rcases hb' with rfl | ⟨z, hz, rfl⟩
      · exact (abs_le.mp (hb x hx)).2
      · linarith only [(abs_le.mp (hl x hx z hz)).2]
  · have hdir (x y : Ω) : g x - L * d x y ≤ g y := by
      refine le_csInf (hne y) ?_
      intro b hb'
      change b = B ∨ ∃ z ∈ G, f z + L * d y z = b at hb'
      rcases hb' with rfl | ⟨z, hz, rfl⟩
      · exact (sub_le_self _ (mul_nonneg hL (hd.nonneg x y))).trans (hup x)
      · have ht := mul_le_mul_of_nonneg_left (hd.triangle x y z) hL
        rw [mul_add] at ht
        linarith only [hcone x z hz, ht]
    intro x y
    change |g x - g y| ≤ _
    have hrev := hdir y x
    rw [hd.symm y x] at hrev
    exact abs_le.mpr ⟨by linarith only [hrev], by linarith only [hdir x y]⟩

variable [Fintype Ω]

/-- Uniform probability of the common exceptional event. -/
def badProb (G : Set Ω) : ℝ := 𝔼 x, (if x ∈ G then 0 else (1 : ℝ))

/-- Compare original and extended means, and then compare the deviations
for an arbitrary adaptive choice. There is no factor counting records. -/
theorem bad_event_loss [Nonempty Ω] (G : Set Ω) (A B : ℝ) (f g : R → Ω → ℝ)
    (hf : ∀ r x, |f r x| ≤ A) (hg : ∀ r x, |g r x| ≤ B)
    (heq : ∀ r, ∀ x ∈ G, g r x = f r x) :
    (∀ r, |(𝔼 x, f r x) - (𝔼 x, g r x)| ≤ (A + B) * badProb G) ∧
    (∀ pick : Ω → R,
      (𝔼 x, |f (pick x) x - (𝔼 y, f (pick x) y)|) ≤
        (𝔼 x, |g (pick x) x - (𝔼 y, g (pick x) y)|) + 2 * (A + B) * badProb G) := by
  let e (x : Ω) := (A + B) * (if x ∈ G then 0 else (1 : ℝ))
  have he : (𝔼 x, e x) = (A + B) * badProb G := by
    unfold badProb e
    rw [Finset.mul_expect]
  have hp (r : R) (x : Ω) : |f r x - g r x| ≤ e x := by
    by_cases hx : x ∈ G
    · simp [e, hx, heq r x hx]
    · simp only [e, ite_eq_right hx, mul_one]
      have h₁ := abs_le.mp (hf r x)
      have h₂ := abs_le.mp (hg r x)
      rw [abs_le]
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  have hm (r : R) : |(𝔼 x, f r x) - (𝔼 x, g r x)| ≤ (A + B) * badProb G := by
    rw [← he, ← Finset.expect_sub_distrib, abs_le, ← Finset.expect_neg_distrib]
    exact ⟨Finset.expect_le_expect fun x _ => (abs_le.mp (hp r x)).1,
      Finset.expect_le_expect fun x _ => (abs_le.mp (hp r x)).2⟩
  refine ⟨hm, fun pick => ?_⟩
  have h (x : Ω) :
      |f (pick x) x - (𝔼 y, f (pick x) y)| ≤
        |g (pick x) x - (𝔼 y, g (pick x) y)| + e x + (A + B) * badProb G := by
    have h₁ := abs_le.mp (hp (pick x) x)
    have h₂ := abs_le.mp (hm (pick x))
    have h₃ := abs_le.mp (le_refl |g (pick x) x - (𝔼 y, g (pick x) y)|)
    rw [abs_le]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  have hav := Finset.expect_le_expect (s := Finset.univ) (fun x _ => h x)
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const, he] at hav
  exact hav.trans_eq (by ring)

/-- A single good event works simultaneously for all records, even
when the actual record is chosen after seeing all the coordinates. -/
theorem uniform_extension [Nonempty Ω] (G : Set Ω) (d : Ω → Ω → ℝ)
    (L A B : ℝ) (f : R → Ω → ℝ) (hd : Distance d) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hf : ∀ r x, |f r x| ≤ A) (hb : ∀ r, ∀ x ∈ G, |f r x| ≤ B)
    (hl : ∀ r, ∀ x ∈ G, ∀ y ∈ G, |f r x - f r y| ≤ L * d x y) :
    ∃ g : R → Ω → ℝ,
      (∀ r x, |g r x| ≤ B) ∧
      (∀ r, ∀ x ∈ G, g r x = f r x) ∧
      (∀ r x y, |g r x - g r y| ≤ L * d x y) ∧
      (∀ r, |(𝔼 x, f r x) - (𝔼 x, g r x)| ≤ (A + B) * badProb G) ∧
      (∀ pick : Ω → R,
        (𝔼 x, |f (pick x) x - (𝔼 y, f (pick x) y)|) ≤
          (𝔼 x, |g (pick x) x - (𝔼 y, g (pick x) y)|) + 2 * (A + B) * badProb G) := by
  let g (r : R) := extend G d L B (f r)
  have hs (r : R) := extend_spec G d L B (f r) hd hL hB (hb r) (hl r)
  exact ⟨g, fun r => (hs r).1, fun r => (hs r).2.1, fun r => (hs r).2.2,
    bad_event_loss G A B f g hf (fun r => (hs r).1) (fun r => (hs r).2.1)⟩

end SarnakK.RecordExtension
