module

public import SarnakK.MarkWaveChartFlag

/-!
# An aligned chart gives a subgroup model with explicit entry cost
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag.RationalChart
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b : ℕ} {U : Flag e S d k s}
    (C : RationalChart U b) (h : U.Arithmetic) (ha : C.Aligned)

local notation "D" => chartCost s b
local notation "F" => C.flag h ha

theorem flag_coord :
    let _ := C.metric
    ((F).space.coord : C.H ≃ (Fin C.a ⊕ Fin C.r → ℝ)) = C.Y := by
  intro _
  apply Equiv.ext
  intro x
  funext i
  cases i <;> rfl

theorem flag_arithmetic :
    let _ := C.metric
    (F).Arithmetic := by
  let _ := C.metric
  have hb := h.pos.trans_le C.large
  have hd := hb.trans_le (chartCost_le s b)
  have he := C.flag_coord h ha
  refine {
    pos := hd
    degree_pos := ?_
    law := ?_
    lattice := ?_
    reps := ?_
    diameter := fun x y => h.diameter (C.ι x) (C.ι y)
    size := ?_
    lower := ?_ }
  · rintro (i|i)
    · exact C.pos (.inl i)
    exact C.pos (.inr i)
  · erw [he]
    exact C.law.mono le_rfl (chartCost_le s b)
  · obtain ⟨m,hm,hm',hΓ⟩ := h.lattice
    have hle := Nat.mul_le_mul_left b.factorial (Nat.pow_le_pow_left (hm.trans C.large) s)
    refine ⟨b.factorial*m^s,hle.trans (by unfold chartCost; omega),
      Nat.mul_pos (Nat.factorial_pos _) (pow_pos hm' _),?_⟩
    erw [he]
    exact C.lattice_bound ha hΓ
  · intro x
    obtain ⟨a,z,hz,hx,hn⟩ := C.triangular.reps Nat.one_pos x
    have hs : scaledLattice C.Y 1 ≤ C.lattice := by
      rw [scaledLattice,Subgroup.closure_le]
      exact ha
    refine ⟨a,z,hs hz,hx,?_⟩
    erw [he]
    exact hn.trans (Nat.cast_le.mpr hd)
  · erw [he]
    exact C.size h
  erw [he]
  exact C.lower h

variable [IsIsometricSMul Gᵐᵒᵖ G]

def model (h : U.Arithmetic) (ha : C.Aligned) : SubgroupModel U D := by
  let _ := C.metric
  let _ := C.right_invariant
  let m := h.lattice.choose
  have hm := h.lattice.choose_spec
  refine {
    H := C.H
    T := C.bundle
    ι := C.ι
    isometry := fun _ _ => rfl
    inc := C.inclusion
    smaller := C.smaller.trans_eq U.rank.symm
    large := C.large.trans (chartCost_le _ _)
    M := m
    pos := hm.2.1
    scale := hm.1
    contains := hm.2.2.multiples
    V := C.flag h ha
    arithmetic := C.flag_arithmetic h ha
    triangular := ?_
    graded_ι := ?_
    projection_ι := ?_ }
  · erw [C.flag_coord h ha]
    exact C.triangular
  · intro i
    obtain ⟨p,hp,_,he⟩ := C.forward i
    refine ⟨p,hp.mono le_rfl (chartCost_le _ _),?_⟩
    erw [C.flag_coord h ha]
    exact he
  intro i
  obtain ⟨p,hp,he⟩ := C.sectionPoly i
  exact ⟨p,hp.mono le_rfl (chartCost_le _ _),he⟩

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag.RationalChart
