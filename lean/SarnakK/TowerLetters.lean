module

public import SarnakK.RowSignInverse
public import SarnakK.MarkWaveJoint

/-!
# Finite input alphabets preserving the inverse-theorem presentation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

open Malcev MarkWave

theorem presented_intervals {Ψ : Presentation → ℕ → Prop} (hi : QuantitativeInverseWhere Ψ) :
    ∃ T : ℕ → Finset Letter, (∀ s : ℕ, 2 ≤ s → IntervalInverse (fun j => signals (T j)) s) ∧
      ∀ j, ∃ v : ℕ, Presented Ψ (T j) v := by
  have aux (s z : ℕ) : ∃ T : Finset Letter, ∃ v : ℕ, 0 < v ∧ Presented Ψ T v ∧
      IntervalProbe (max 2 s) (z+1) v T := by
    obtain ⟨C,hC⟩ := hi.finite (le_max_left 2 s)
    obtain ⟨T,_,hT,h⟩ := hC (z+1) (Nat.succ_pos _)
    exact ⟨T,_,inverseBound_pos C (z+1),hT,h⟩
  choose T v hv hp ht using aux
  refine ⟨fun j => T j.unpair.1 j.unpair.2,?_,fun _ => ⟨_,hp _ _⟩⟩
  intro s hs η hη
  obtain ⟨z,hz⟩ := exists_nat_one_div_lt hη
  have hv' := hv s z
  refine ⟨Nat.pair s z,(v s z:ℝ)⁻¹/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (v s z)] with N hN
  intro g hg hU
  have ht' := ht s z N hN g hg
  rw [max_eq_right hs] at ht'
  have he : (↑(z+1):ℝ)⁻¹ ≤ η := by
    rw [Nat.cast_add,Nat.cast_one,← one_div]
    exact hz.le
  obtain ⟨w,hw,hw'⟩ := ht' (he.trans hU)
  rw [Nat.unpair_pair]
  exact ⟨w,hw,signals_unit hw,hw'⟩

end SarnakK.Hecke
