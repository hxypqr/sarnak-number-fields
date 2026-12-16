module

public import SarnakK.OrbitDilation
public import SarnakK.CompactLimit

/-!
# Undoing multiplication on the residue coordinates of the ordinary law

To recover a residue modulo m, use the dilated residue modulo N(a)m.
Equality at that finer modulus implies equality of the original residues
modulo m, since a divides the rational integer N(a). This gives a
continuous map on the whole product of residue spaces. On sampled states
it recovers all the original residues simultaneously almost everywhere.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction NumberField Classical

abbrev ResidueTower (K : Type) [Field K] [NumberField K] :=
  ∀ m : ℕ+, Fin (Module.finrank ℚ K) → ZMod (m : ℕ)

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
local notation "dK" => Module.finrank ℚ K
local notation "Y" => CompactOrbit K

def undoModulus (ha : a ≠ 0) (m : ℕ+) : ℕ+ :=
  ⟨Ideal.absNorm (Ideal.span {a}) * (m : ℕ), Nat.mul_pos (by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact ha) m.property⟩

theorem residueVector_cancel (e : Coordinates K) (ha : a ≠ 0) (m : ℕ+) {x y : 𝓞 K}
    (h : residueVector e (undoModulus ha m) (a*x) =
      residueVector e (undoModulus ha m) (a*y)) :
    residueVector e m x = residueVector e m y := by
  let M := (undoModulus ha m : ℕ)
  have hd (j : Fin dK) : (M : ℤ) ∣ e (a*x - a*y) j := by
    apply (CharP.intCast_eq_zero_iff (ZMod M) M _).mp
    rw [map_sub, Pi.sub_apply, Int.cast_sub, sub_eq_zero]
    exact congrFun h j
  choose t ht using hd
  have he : a*x - a*y = M • e.symm t := by
    apply e.injective
    rw [map_nsmul, e.apply_symm_apply]
    funext j
    rw [Pi.smul_apply, nsmul_eq_mul, ht]
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {a}))
  have hxy : x - y = (m : ℕ) • (b * e.symm t) := by
    apply mul_left_cancel₀ ha
    rw [mul_sub, he]
    simp only [nsmul_eq_mul]
    change ((Ideal.absNorm (Ideal.span {a}) * (m : ℕ) : ℕ) : 𝓞 K) * e.symm t =
      a * (((m : ℕ) : 𝓞 K) * (b * e.symm t))
    rw [Nat.cast_mul, hb]
    ring
  funext j
  have hd' : ((m : ℕ) : ℤ) ∣ e (x - y) j := by
    rw [hxy, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
  have hz := (CharP.intCast_eq_zero_iff (ZMod (m : ℕ)) (m : ℕ) _).mpr hd'
  rw [map_sub, Pi.sub_apply, Int.cast_sub, sub_eq_zero] at hz
  exact hz

/-- All preimages give the same output by `residueVector_cancel`.
Coordinates outside the image are assigned the zero vector. -/
def undoLayer (e : Coordinates K) (ha : a ≠ 0) (m : ℕ+)
    (z : Fin dK → ZMod (undoModulus ha m : ℕ)) : Fin dK → ZMod (m : ℕ) :=
  if h : ∃ n : 𝓞 K, residueVector e (undoModulus ha m) (a*n) = z then
    residueVector e m (Classical.choose h)
  else 0

theorem undoLayer_state (e : Coordinates K) (ha : a ≠ 0) (m : ℕ+) (n : 𝓞 K) :
    undoLayer e ha m (residueVector e (undoModulus ha m) (a*n)) = residueVector e m n := by
  have h : ∃ t : 𝓞 K, residueVector e (undoModulus ha m) (a*t) =
      residueVector e (undoModulus ha m) (a*n) := ⟨n, rfl⟩
  rw [undoLayer, dite_eq_left h]
  exact residueVector_cancel e ha m (Classical.choose_spec h)

def undoResidue (e : Coordinates K) (ha : a ≠ 0) (z : ResidueTower K) : ResidueTower K :=
  fun m => undoLayer e ha m (z (undoModulus ha m))

theorem continuous_undoResidue (e : Coordinates K) (ha : a ≠ 0) :
    Continuous (undoResidue e ha) := by
  refine continuous_pi fun m => ?_
  have h : Continuous (undoLayer e ha m) := continuous_of_discreteTopology
  exact h.comp (continuous_apply (undoModulus ha m))

theorem undoResidue_state (e : Coordinates K) (ha : a ≠ 0) (n : 𝓞 K) :
    undoResidue e ha (dilateState e a (state e n)).2 = (state e n).2 := by
  rw [← state_mul e ha n]
  funext m
  exact undoLayer_state e ha m n

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ}
    {l : Filter ℕ} {μ : Measure (CompactOrbit K)}

/-- Two continuous discrete observations agreeing on all arithmetic
states agree almost everywhere for every sampled limit. -/
theorem Samples.ae_eq_of_discrete [l.NeBot] [IsFiniteMeasure μ] (h : Samples e Ω R l μ)
    {V : Type} [TopologicalSpace V] [DiscreteTopology V]
    {u v : Y → V} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ n, u (state e n) = v (state e n)) : ∀ᵐ x ∂μ, u x = v x := by
  letI := compactOrbit_borel K
  let d (z : V × V) : ℝ := if z.1 = z.2 then 0 else 1
  have hd : Continuous d := continuous_of_discreteTopology
  let g : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => d (u x, v x), hd.comp (hu.prodMk hv)⟩
  have hg (x : Y) : g x = if u x = v x then 0 else 1 := rfl
  have hg0 (n : 𝓞 K) : g (state e n) = 0 := by rw [hg, ite_eq_left (he n)]
  have ht := h g
  simp only [hg0, Finset.sum_const_zero, zero_div] at ht
  have hz : (∫ x, g x ∂μ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  have hn : (0 : Y → ℝ) ≤ ⇑g := by
    intro x
    change 0 ≤ g x
    rw [hg]
    split <;> norm_num
  have hae : ∀ᵐ x ∂μ, g x = 0 :=
    (integral_eq_zero_iff_of_nonneg hn (BoundedContinuousFunction.integrable μ g)).mp hz
  filter_upwards [hae] with x hx
  by_contra hne
  rw [hg, ite_eq_right hne] at hx
  exact one_ne_zero hx

theorem Samples.undo [l.NeBot] [IsFiniteMeasure μ] (h : Samples e Ω R l μ)
    (ha : a ≠ 0) : ∀ᵐ x ∂μ, undoResidue e ha (dilateState e a x).2 = x.2 := by
  letI : Countable ℕ+ := PNat.coe_injective.countable
  have hu : Continuous (fun x : Y => undoResidue e ha (dilateState e a x).2) :=
    (continuous_undoResidue e ha).comp (continuous_snd.comp (continuous_dilateState e a))
  have hm (m : ℕ+) :
      ∀ᵐ x ∂μ, undoResidue e ha (dilateState e a x).2 m = x.2 m := by
    refine h.ae_eq_of_discrete (u := fun x => undoResidue e ha (dilateState e a x).2 m)
      (v := fun x => x.2 m) ((continuous_apply m).comp hu)
      ((continuous_apply m).comp continuous_snd) ?_
    exact fun n => congrFun (undoResidue_state e ha n) m
  exact (ae_all_iff.mpr hm).mono fun _ hx => funext hx

end SarnakK.OrdinaryLaw
