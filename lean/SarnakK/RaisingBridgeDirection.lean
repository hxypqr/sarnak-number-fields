module

public import SarnakK.RaisingBridgeGridForm

/-!
# Pulling relations along scaled horizontal directions

Multiplication by a rational scalar transfers a relation after adjusting
its integer denominator and the allowed error.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open MvPolynomial
open scoped Classical

theorem Relation.rescale {ι : Type} {s d b : ℕ} {W : Set (ι → ℝ)} {B E : ℝ}
    {f g : (ι → ℝ) → ℝ} (h : Relation s f W d B) {a : ℤ}
    (he : ∀ x, (b:ℝ) * g x = a * f x) (hb : |(a:ℝ)| * B ≤ E) :
    Relation s g W (b*d) E := by
  obtain ⟨P,hP,h⟩ := h
  refine ⟨C a * P,(totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hP),?_⟩
  intro x hx
  rw [Nat.cast_mul,map_mul,eval₂Hom_C,Int.coe_castRingHom,
    show (b:ℝ) * d * g x = (a:ℝ) * (d * f x) by
      rw [mul_comm (b:ℝ),mul_assoc,he]; ring,← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)).trans hb

theorem Relation.natural {ι : Type} {s d b : ℕ} {W : Set (ι → ℝ)} {B E : ℝ}
    {f g : (ι → ℝ) → ℝ} (h : Relation s f W d B)
    (he : ∀ x, g x = b * f x) (hb : (b:ℝ) * B ≤ E) :
    Relation s g W d E := by
  have hh := h.rescale (b := 1) (a := b) (g := g) (fun x => by simp [he])
    (E := E) (by simpa using hb)
  rwa [one_mul] at hh

end SarnakK.Horizontal

namespace SarnakK.PrimeTransfer.HorizontalForm
open Malcev MvPolynomial
open scoped Classical

variable {p : Presentation} {M : Realization p} {s D F d t : ℕ}

def raise (w : HorizontalForm M s D) (hs : s ≤ t) (hd : D ≤ F) : HorizontalForm M t F where
  P := w.P
  degree := w.degree.trans hs
  height m := (w.height m).trans hd
  nz := w.nz
  add := w.add

theorem rational_relation {ι : Type} {W : Set (ι → ℝ)} {g : (ι → ℝ) → M.G}
    {χ : M.G → ℝ} (ha : ∀ x y, χ (x*y) = χ x + χ y)
    (hn : ∃ x, χ x ≠ 0) {P : MvPolynomial (Fin p.dim) ℚ} (h : PolySize s D P)
    (he : ∀ x, χ x = P.eval₂ (algebraMap ℚ ℝ) (M.law.coord x)) (hd : 0 < D)
    (hs : s ≤ t) (hf : D^clearExponent p.dim s ≤ F)
    (hrel : Horizontal.Relation t (χ ∘ g) W d D) :
    ∃ w : HorizontalForm M t F, Horizontal.Relation t (w.value ∘ g) W d F := by
  obtain ⟨b,w,_,hb,hw⟩ := rational ha hn h he hd
  refine ⟨w.raise hs hf,hrel.natural (b := b) (fun x => hw (g x)) ?_⟩
  have hh : b * D ≤ F := (Nat.mul_le_mul_right _ hb).trans (by
    rw [← pow_succ]
    exact hf)
  exact_mod_cast hh

end SarnakK.PrimeTransfer.HorizontalForm
