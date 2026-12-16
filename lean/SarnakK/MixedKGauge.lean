module

public import SarnakK.MixedKSlab
public import SarnakK.RowSignIntegralForm

/-!
# Fixing the horizontal coordinates by a bounded left translation

The right factor stays unchanged. Only the smooth left errors enter
the height bound, regardless of the sizes of the right factors.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical
open SimLift TwoStep ColourMatrix

variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "D" => (ι → ℝ)
local notation "G" => ((Fin r → ℝ) × ℝ)

def action (W : Fin r → D) : D →ₗ[ℝ] U where
  toFun u i := pair (W i) u
  map_add' x y := by ext; simp [pair,mul_add,Finset.sum_add_distrib]
  map_smul' s x := by ext; simp [pair,Finset.mul_sum,mul_left_comm]

def adjust (W : Fin r → D) (u : D) (g : G) : G :=
  (action W u - g.1,0)

def centre (L : SkewLaw r) (W : Fin r → D) (u : D) (g : G) : ℝ :=
  (mul L.B (adjust W u g) g).2

theorem adjust_mul (L : SkewLaw r) (W : Fin r → D) (u : D) (g : G) :
    mul L.B (adjust W u g) g = (action W u,centre L W u g) := by
  apply Prod.ext
  · exact sub_add_cancel _ _
  rfl

def cost (L : SkewLaw r) (M : ℝ) := 2*M+L.scale*M^2

theorem cost_ge (L : SkewLaw r) {M : ℝ} (hm : 0 ≤ M) : M ≤ cost L M := by
  unfold cost
  exact (by linarith : M ≤ 2*M).trans (le_add_of_nonneg_right (mul_nonneg L.pos (sq_nonneg _)))

theorem mul_bound (L : SkewLaw r) {x y : G} {M : ℝ} (hm : 0 ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖mul L.B x y‖ ≤ cost L M := by
  have h := small_product (X:=Unit) (S:=Set.univ) (E₁:=fun _ => x) (E₂:=fun _ => y)
    hm L.pos L.bound (fun _ _ => by simpa [Prod.norm_def,Real.norm_eq_abs] using hx)
    (fun _ _ => by simpa [Prod.norm_def,Real.norm_eq_abs] using hy) () (Set.mem_univ _)
  simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,cost] using h

theorem adjust_comparison (L : SkewLaw r) (W : Fin r → D)
    {u v : D} {g h E R : G} {M : ℝ} (hm : 0 ≤ M)
    (hg : ‖g.1 - action W u‖ ≤ M) (hh : ‖h.1 - action W v‖ ≤ M)
    (he : ‖E‖ ≤ M) (hcomp : g = mul L.B (mul L.B E h) R) :
    ∃ ε : G, ‖ε‖ ≤ cost L (cost L M) ∧
      (action W u,centre L W u g) =
        mul L.B (mul L.B ε (action W v,centre L W v h)) R := by
  let a := adjust W u g
  let b := adjust W v h
  have ha : ‖a‖ ≤ M := by
    rw [norm_sub_rev] at hg
    simpa [a,adjust,Prod.norm_def,hm] using hg
  have hb : ‖inverse b‖ ≤ M := by
    simpa [b,adjust,inverse,Prod.norm_def,hm] using hh
  refine ⟨mul L.B (mul L.B a E) (inverse b),
    mul_bound L (hm.trans (cost_ge L hm)) (mul_bound L hm ha he)
      (hb.trans (cost_ge L hm)),?_⟩
  rw [← adjust_mul,← adjust_mul]
  change mul L.B a g =
    mul L.B (mul L.B (mul L.B (mul L.B a E) (inverse b)) (mul L.B b h)) R
  rw [TwoStep.assoc L.B (mul L.B a E),cancel_left L.B L.alt b h,hcomp]
  simp only [TwoStep.assoc]

end SarnakK.MixedCentral
