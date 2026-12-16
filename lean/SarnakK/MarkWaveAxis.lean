module

public import SarnakK.MarkWaveQuotient
public import SarnakK.HeckeBridgeCircleNorm

/-!
# The last coordinate modulo one

Only the displacement estimate along the central direction needs
group information beyond the triangular chart. Constancy of an
observable on the fibres follows from the recorded lattice shifts.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev.Axis
open NumberField Vertical AddCircle
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {r d : ℕ} {A : Chart r} {L : ℝ} {F : Space r → ℂ} {j : Fin r}

abbrev Base (j : Fin r) := {i : Fin r // i ≠ j} → ℝ
abbrev Cylinder (j : Fin r) := Base j × 𝕋

def move (j : Fin r) (t : ℝ) (x : Space r) : Space r :=
  fun i => x i + if i = j then t else 0

def Central (A : Chart r) (j : Fin r) : Prop :=
  ∀ x t, ‖A.displacement x (move j t x)‖ ≤ |t|

def pack (j : Fin r) (x : Space r) : Cylinder j := (fun i => x i.val,x j)

def insert (b : Base j) (x : ℝ) : Space r := fun i => if h : i = j then x else b ⟨i,h⟩

def circle (j : Fin r) : CircleShift (Cylinder j) where
  act z y := (y.1,z+y.2)
  zero x := by simp
  add z t x := by simp [add_assoc]

theorem move_pack (j : Fin r) (x : Space r) (t : ℝ) :
    pack j (move j t x) = (circle j).act t (pack j x) := by
  apply Prod.ext
  · funext i
    simp [pack,move,i.property,circle]
  simp [pack,move,circle,add_comm]

theorem pack_insert (b : Base j) (x : ℝ) : pack j (insert b x) = (b,(x:𝕋)) := by
  apply Prod.ext
  · funext i
    simp [pack,insert,i.property]
  simp [pack,insert]

theorem pack_onto (j : Fin r) : Function.Surjective (pack j) := by
  rintro ⟨b,z⟩
  obtain ⟨x,rfl,_⟩ := circle_representative z
  exact ⟨insert b x,pack_insert b x⟩

theorem last_shift (A : Chart r) (hj : ∀ i, i ≤ j) (x : Space r) (t : ℝ) :
    A.shift j x t = move j t x := by
  funext i
  rcases (hj i).eq_or_lt with rfl|hi
  · simp [Chart.shift,A.diagonal,move]
  simp [Chart.shift,A.earlier j i hi,move,hi.ne]

theorem pack_equal (hj : ∀ i, i ≤ j) (hF : A.Observable L F) {x y : Space r}
    (h : pack j x = pack j y) : F x = F y := by
  obtain ⟨hb,he⟩ := Prod.mk.inj h
  obtain ⟨m,hm⟩ := (coe_eq_zero_iff (1:ℝ) (x := x j-y j)).mp
    (by rw [AddCircle.coe_sub,he,sub_self])
  have heq : A.shift j y m = x := by
    rw [last_shift _ hj]
    funext i
    by_cases hi : i = j
    · subst i
      simp only [zsmul_eq_mul,mul_one] at hm
      simp [move,hm]
    simpa [move,hi] using (congrFun hb ⟨i,hi⟩).symm
  exact heq ▸ hF.period j y m

def read (j : Fin r) (F : Space r → ℂ) (b : Cylinder j) :=
  F ((pack_onto j b).choose)

theorem read_pack (hj : ∀ i, i ≤ j) (hF : A.Observable L F) (x : Space r) :
    read j F (pack j x) = F x := pack_equal hj hF (pack_onto j _).choose_spec

theorem read_variation (hj : ∀ i, i ≤ j) (hF : A.Observable L F)
    (hL : 0 ≤ L) (hc : Central A j) (y : Cylinder j) (z : 𝕋) :
    ‖read j F y - read j F ((circle j).act z y)‖ ≤ L * ‖z‖ := by
  obtain ⟨x,rfl⟩ := pack_onto j y
  obtain ⟨t,rfl,ht,_⟩ := circle_representative z
  rw [← move_pack,read_pack hj hF,read_pack hj hF,← ht]
  exact (hF.lip _ _).trans (mul_le_mul_of_nonneg_left (hc _ _) hL)

end SarnakK.Malcev.Axis
