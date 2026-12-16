module

public import SarnakK.OrbitDilation

/-!
# Ideal quotients and divisibility on the compact orbit

The quotient by a nonzero ideal is read from a single vector of
residues, at the positive modulus given by the ideal norm. Lifting a
vector coordinatewise gives its class without requiring any topology
on the ideal quotient. Translation acts on that class by addition.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped NumberField Classical MeasureTheory

variable {K : Type} [Field K] [NumberField K]

def idealModulus (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : ℕ+ :=
  ⟨Ideal.absNorm I, Nat.pos_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI)⟩

theorem residueLift_mod (e : Coordinates K) (m : ℕ+)
    (z : Fin (Module.finrank ℚ K) → ZMod (m : ℕ)) (j : Fin (Module.finrank ℚ K)) :
    (e (residueLift e m z) j : ZMod (m : ℕ)) = z j :=
  congrFun (residueVector_lift e m z) j

/-- Equal coordinates modulo the norm give equal classes modulo the
ideal, since the norm itself is an element of the ideal. -/
theorem ideal_eq_of_residue (e : Coordinates K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (x y : 𝓞 K) (h : ∀ j, (e x j : ZMod (idealModulus I hI : ℕ)) = (e y j : ZMod (idealModulus I hI : ℕ))) :
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := by
  have hd (j : Fin (Module.finrank ℚ K)) :
      ∃ t : ℤ, e x j - e y j = (Ideal.absNorm I : ℤ) * t :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (e y j) (e x j) (Ideal.absNorm I)).mp (h j).symm
  choose t ht using hd
  have he : x - y = Ideal.absNorm I • e.symm t := by
    apply e.injective
    funext j
    rw [map_sub, Pi.sub_apply, map_nsmul, Pi.smul_apply, e.apply_symm_apply, nsmul_eq_mul]
    exact ht j
  apply Ideal.Quotient.eq.mpr
  rw [he, nsmul_eq_mul]
  exact I.mul_mem_right _ (Ideal.absNorm_mem I)

def readIdeal (e : Coordinates K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (x : CompactOrbit K) : 𝓞 K ⧸ I :=
  Ideal.Quotient.mk I (residueLift e (idealModulus I hI) (x.2 (idealModulus I hI)))

theorem readIdeal_state (e : Coordinates K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (n : 𝓞 K) :
    readIdeal e I hI (state e n) = Ideal.Quotient.mk I n := by
  unfold readIdeal
  refine ideal_eq_of_residue e I hI _ n fun j => ?_
  exact (residueLift_mod e _ _ j).trans (readResidue_state e n _ j)

theorem readIdeal_shiftState (e : Coordinates K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (i : 𝓞 K) (x : CompactOrbit K) :
    readIdeal e I hI (shiftState e i x) = readIdeal e I hI x + Ideal.Quotient.mk I i := by
  unfold readIdeal
  rw [← map_add]
  refine ideal_eq_of_residue e I hI _ _ fun j => ?_
  simp only [shiftState, residueLift_mod, map_add, Pi.add_apply, Int.cast_add]

theorem continuous_readIdeal (e : Coordinates K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (g : (𝓞 K ⧸ I) → ℝ) : Continuous (fun x => g (readIdeal e I hI x)) := by
  let m := idealModulus I hI
  let f (z : Fin (Module.finrank ℚ K) → ZMod (m : ℕ)) :=
    g (Ideal.Quotient.mk I (residueLift e m z))
  have hf : Continuous f := continuous_of_discreteTopology
  have hx : Continuous (fun x : CompactOrbit K => x.2 m) :=
    (continuous_apply m).comp continuous_snd
  exact hf.comp hx

theorem measurable_readIdeal (e : Coordinates K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (g : (𝓞 K ⧸ I) → ℝ) : Measurable[residueBase K] (fun x => g (readIdeal e I hI x)) := by
  let m := idealModulus I hI
  let f (z : Fin (Module.finrank ℚ K) → ZMod (m : ℕ)) :=
    g (Ideal.Quotient.mk I (residueLift e m z))
  have hf : Continuous f := continuous_of_discreteTopology
  have hs : Measurable[residueBase K] (fun x : CompactOrbit K => x.2) :=
    comap_measurable _
  have hx : Measurable[residueBase K] (fun x : CompactOrbit K => x.2 m) :=
    (measurable_pi_apply (X := fun n : ℕ+ => Fin (Module.finrank ℚ K) → ZMod (n : ℕ)) m).comp hs
  exact hf.measurable.comp hx

def dividesState (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0) (x : CompactOrbit K) : ℝ :=
  if readIdeal e (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha) x = 0 then 1 else 0

theorem continuous_dividesState (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0) :
    Continuous (dividesState e a ha) :=
  continuous_readIdeal e (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha)
    (fun z => if z = 0 then 1 else 0)

theorem measurable_dividesState (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0) :
    Measurable[residueBase K] (dividesState e a ha) :=
  measurable_readIdeal e (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha)
    (fun z => if z = 0 then 1 else 0)

theorem abs_dividesState_le (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0)
    (x : CompactOrbit K) : |dividesState e a ha x| ≤ 1 := by
  unfold dividesState
  split <;> norm_num

theorem norm_dividesState_le (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0)
    (x : CompactOrbit K) : ‖dividesState e a ha x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_dividesState_le e a ha x

theorem norm_dividesState_map_le (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0) :
    ‖(⟨dividesState e a ha, continuous_dividesState e a ha⟩ : C(CompactOrbit K, ℝ))‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  exact norm_dividesState_le e a ha

theorem dividesState_state (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0) (n : 𝓞 K) :
    dividesState e a ha (state e n) = if a ∣ n then 1 else 0 := by
  simp only [dividesState, readIdeal_state, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

end SarnakK.OrdinaryLaw
