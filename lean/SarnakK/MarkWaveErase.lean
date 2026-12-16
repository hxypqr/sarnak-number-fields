module

public import SarnakK.MarkWaveFlag

/-!
# Coordinates for the quotient by the last line

Deleting the last coordinate identifies exactly the central cosets.
Filling the deleted coordinate by zero gives a section on paths.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s : ℕ}
    (U : Bundle.Flag e S (d+1) k s)

local notation "π" => U.line.quotientMap.π
local notation "Q" => G ⧸ U.line.subgroup

def erase (x : G) : (U.I → ℝ) × Space d := ((U.coord x).1,fun i => (U.coord x).2 i.castSucc)

def fill (y : (U.I → ℝ) × Space d) := U.coord.symm (y.1,Fin.snoc y.2 0)

theorem fill_coord (y : (U.I → ℝ) × Space d) :
    U.coord (U.fill y) = (y.1,Fin.snoc y.2 0) := U.coord.apply_symm_apply _

theorem erase_fill (y : (U.I → ℝ) × Space d) : U.erase (U.fill y) = y := by
  apply Prod.ext
  · simp [erase,fill_coord]
  funext j
  simp [erase,fill_coord]

theorem erase_mul (x : G) (t : ℝ) : U.erase (x*U.line.z t) = U.erase x := by
  obtain ⟨ha,_,hb⟩ := U.action x (Fin.last d) t
  refine Prod.ext ha (funext fun i => ?_)
  change (U.coord (x*U.z (Fin.last d) t)).2 i.castSucc = _
  rw [(hb _ (Fin.le_last _)).1,Pi.single_eq_of_ne (Fin.castSucc_ne_last i),add_zero]
  rfl

theorem erase_iff (x y : G) : π x = π y ↔ U.erase x = U.erase y := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ : ∃ t, U.line.z t = x⁻¹*y := QuotientGroup.eq.mp h
    rw [← U.erase_mul x t,ht,mul_inv_cancel_left]
  intro h
  let t := (U.coord y).2 (Fin.last d) - (U.coord x).2 (Fin.last d)
  have he : x*U.line.z t = y := by
    have h' := (U.erase_mul x t).trans h
    apply U.coord.injective
    have hf := congrArg Prod.fst h'
    refine Prod.ext hf (funext ?_)
    intro i
    refine Fin.lastCases ?_ (fun j => congrFun (congrArg Prod.snd h') j) i
    change (U.coord (x*U.z (Fin.last d) t)).2 (Fin.last d) = _
    rw [((U.action x _ t).2.2 _ le_rfl).1,Pi.single_eq_same]
    exact add_sub_cancel _ _
  exact QuotientGroup.eq.mpr (show ∃ t, U.line.z t = x⁻¹*y from
    ⟨t,by rw [← he,inv_mul_cancel_left]⟩)

def quotientCoord : Q ≃ ((U.I → ℝ) × Space d) where
  toFun q := U.erase (U.line.quotientMap.onto q).choose
  invFun y := π (U.fill y)
  left_inv q := by
    have hh := (U.line.quotientMap.onto q).choose_spec
    exact ((U.erase_iff _ _).mpr (U.erase_fill _)).trans hh
  right_inv y := ((U.erase_iff _ _).mp (U.line.quotientMap.onto (π (U.fill y))).choose_spec).trans
    (U.erase_fill y)

theorem quotientCoord_apply (x : G) : U.quotientCoord (π x) = U.erase x :=
  (U.erase_iff _ _).mp (U.line.quotientMap.onto (π x)).choose_spec

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
