module

public import SarnakK.SkewKLaw

/-!
# A bounded two-step quotient of any noncommutative realization
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev PowerPath
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}

namespace FirstBreak

def price (r : ℕ) := r*r+4

theorem rescale_le {r D : ℕ} (hr : r ≤ D) (hd : 2 ≤ D) :
    rescale r D ≤ ((D^price r:ℕ):ℝ) := by
  have hr' : (r:ℝ) ≤ D := by exact_mod_cast hr
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  unfold rescale price
  rw [Nat.cast_pow]
  calc
    _ ≤ (D:ℝ)*D*D*(D:ℝ)^(r*r+1) := by gcongr
    _ = _ := by rw [pow_add,pow_add (D:ℝ) (r*r) 4]; ring

theorem central_le (h : NilSize M s D) (j : Fin p.dim) (hd : 2 ≤ D) :
    2 * mult M j ≤ D^price p.dim := by
  calc
    _ ≤ D * D^(p.dim*p.dim) := Nat.mul_le_mul hd (mult_le h j)
    _ = D^(p.dim*p.dim+1) := by rw [pow_succ',mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold price; omega)

def project (h : NilSize M s D) (j : Fin p.dim) (x : M.G) : Space j.val × ℝ :=
  (front j (logarithm h x),2 * (mult M j:ℝ) * logarithm h x j)

theorem project_mul (h : NilSize M s D) (hj : Stable M j) (x y : M.G) :
    project h j (x*y) = TwoStep.mul (law h j).B (project h j x) (project h j y) := by
  apply Prod.ext
  · funext i
    exact prefix_log h hj x y ⟨i.val,lt_trans i.isLt j.isLt⟩ i.isLt
  · change 2*(mult M j:ℝ)*logarithm h (x*y) j =
      2*(mult M j:ℝ)*logarithm h x j + 2*(mult M j:ℝ)*logarithm h y j +
        twist M j (front j (logarithm h x)) (front j (logarithm h y))
    rw [product_log h hj,twist_jump h hj]
    ring

def quotient (h : NilSize M s D) (hr : p.dim ≤ D) (hd : 2 ≤ D)
    (hj : Stable M j) (hn : ∃ x y, jump M j x y ≠ 0) :
    SkewQuotient h j.val (D^price p.dim) where
  law := law h j
  nonzero := law_nonzero h hj hn
  scale := rescale_le hr hd
  horizontal := fun i k => if k = (⟨i.val,lt_trans i.isLt j.isLt⟩ : Fin p.dim) then 1 else 0
  central := fun k => if k = j then ((2 * mult M j : ℕ):ℤ) else 0
  hbound := by
    intro i k
    split
    · simpa using (Nat.one_le_pow (price p.dim) D (by omega))
    · simp
  cbound := by
    intro k
    split
    · simpa only [Int.natAbs_natCast] using central_le h j hd
    · simp
  π := project h j
  first := by
    intro x i
    simp [project,front,ite_mul]
  second := by
    intro x
    simp [project,ite_mul]
  map_mul := project_mul h hj
  onto := by
    intro u
    refine ⟨(logarithm h).symm (pad j u),?_⟩
    simp [project,front_pad]

theorem exists_quotient (h : NilSize M s D) (hr : p.dim ≤ D) (hd : 2 ≤ D)
    (hn : ¬ (∀ x y : M.G, Commute x y)) :
    ∃ r < p.dim, Nonempty (SkewQuotient h r (D^price p.dim)) := by
  obtain ⟨j,hj,hj'⟩ := first hn
  exact ⟨j.val,j.isLt,⟨quotient h hr hd hj hj'⟩⟩

end FirstBreak
end SarnakK.PrimeTransfer.MarkWave.NilPair
