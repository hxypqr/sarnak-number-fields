module

public import SarnakK.RealizeKQuasiSpectrum
public import SarnakK.RealizeKQuasiScales

/-!
# Quasipolynomial localized correlation on a cyclic group

The same rank bound controls the Bohr set and its centered logarithmic
coordinates. The tent always has radius one quarter.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {z b N : ℕ}
  {S : Finset (AddChar G ℂ)} {φ : G → AddChar G ℂ}

theorem dyadic_symmetry (hs : S.card ≤ rank b)
    (h : LocallyAdditive φ (bohr S (1/4)))
    (hb : SkewBound φ (bohr S (1/4)) (((signal b:ℝ)⁻¹)^4)) :
    ∃ T : Finset (AddChar G ℂ), T.card ≤ S.card + rows b ∧ S ⊆ T ∧
      ∀ x ∈ bohr T (radius b:ℝ)⁻¹, ∀ y ∈ bohr T (radius b:ℝ)⁻¹,
        ‖φ x y - φ y x‖ ≤ (tolerance b:ℝ)⁻¹ := by
  have := signal_pos b
  have := tolerance_pos b
  exact logarithmic_symmetry h hb (by positivity) (by positivity) (rows_pos b) (steps_pos b)
    (rows_good b) steps_good (by positivity) radius_good (wave_good hs)

theorem full_chart {M r : ℕ} [NeZero M] (S : Finset (AddChar (ZMod M) ℂ))
    (hr : S.card+1 ≤ r) : Nonempty (Lattice.Chart S r) := by
  let T := Insert.insert ZMod.stdAddChar S
  have ht : T.card ≤ r := (Finset.card_insert_le ..).trans hr
  let χ (i : Fin r) := if hi : i.val < T.card then (T.equivFin.symm ⟨i.val,hi⟩).val
    else ZMod.stdAddChar
  have hm (i : Fin r) : χ i ∈ T := by
    unfold χ
    split
    · exact (T.equivFin.symm _).property
    exact Finset.mem_insert_self _ _
  have hs (ψ) (hψ : ψ ∈ T) : ∃ i, χ i = ψ := by
    let j := T.equivFin ⟨ψ,hψ⟩
    refine ⟨j.castLE ht,?_⟩
    have hj : (j.castLE ht).val < T.card := j.isLt
    rw [show χ _ = _ from dite_eq_left hj]
    exact congrArg Subtype.val (T.equivFin.symm_apply_apply ⟨ψ,hψ⟩)
  have hj : ∃ i, Function.Injective (χ i) := by
    obtain ⟨i,hi⟩ := hs ZMod.stdAddChar (Finset.mem_insert_self _ _)
    exact ⟨i,by rw [hi]; exact ZMod.injective_stdAddChar⟩
  exact ⟨Lattice.chart_of (Finset.subset_insert _ _) χ ht hm hs hj⟩

set_option maxHeartbeats 600000 in
theorem dyadic_cyclic [NeZero N] {f : ZMod N → ℂ} (hz : 0 < z) (hb : 0 < b)
    (hc : Cost.signal z ≤ 2^b) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hu : (Cost.power z:ℝ)⁻¹ ≤ gowersPower 2 f) :
    ∃ T : Finset (AddChar (ZMod N) ℂ), ∃ C : Lattice.Chart T (rank b),
      ∃ Q : Lattice.Form (rank b), ∃ (y : ZMod N) (χ : AddChar (ZMod N) ℂ),
      ((inner b:ℝ)⁻¹/100)^(2*rank b) * ((signal b:ℝ)⁻¹/2) ≤
        ‖coefficient (fun t => f (y+t) * Torus.phase (Q (C.log t) (C.log t)) *
          tent (1/4) (C.log t)) χ‖ := by
  obtain ⟨B,ψ,S,φ,hm,hs,h,hψ,ht⟩ := dyadic_spectrum hz hb hc hf hu
  have hp : 0 < ((2:ℝ)^b)⁻¹ := by positivity
  have hsk := skew_of_spectrum h hψ hf hp.le hp.le hm ht
  rw [signal_inv] at hsk
  have hS : S.card + rows b + 1 ≤ rank b :=
    Nat.add_le_add_right (Nat.add_le_add_right hs _) _
  obtain ⟨T,hT,hst,hT'⟩ := dyadic_symmetry (by omega) h hsk
  obtain ⟨C⟩ := full_chart T (r := rank b) (by omega)
  have hR : rank b ≤ rank b := le_rfl
  have hφ := restrict_additive h hst (radius_le (z := b))
  obtain ⟨Q,hQ⟩ := C.primitive radius_le hφ (by positivity) hT'
  have hi := inner_primitive hR
  have hi' := inner_signal (z := b)
  rw [← signal_inv] at hi'
  have hq := tolerance_good hR
  rw [← signal_inv] at hq
  have := inner_pos b
  obtain ⟨y,χ,hh⟩ := localized_frequency C Q (restrict_additive h hst le_rfl)
    hψ hf hp hp hm ht (by positivity) (inner_small b)
    (by norm_num : (0:ℝ) < 1/4) hi'
    (fun x y hx hy => (hQ x y (hx.trans hi) (hy.trans hi)).trans hq)
  rw [signal_inv] at hh
  exact ⟨T,C,Q,y,χ,hh⟩

end SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
