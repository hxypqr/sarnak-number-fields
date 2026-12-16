module

public import SarnakK.Geometry

/-!
# A finite coordinate version of the lattice Riemann sum
-/

@[expose] public section
noncomputable section
namespace SarnakK.KaiForms
open Filter Topology MeasureTheory BoxIntegral.unitPartition
open scoped Pointwise Classical

variable {ι X : Type} [Fintype ι]

def meshPoint (e : X ≃ (ι → ℤ)) (n : ℕ) (z : X) (i : ι) : ℝ :=
  (e z i : ℝ) / n

omit [Fintype ι] in
theorem meshPoint_injective (e : X ≃ (ι → ℤ)) {n : ℕ} (hn : 0 < n) :
    Function.Injective (meshPoint e n) := by
  intro x y h
  apply e.injective
  funext i
  have hc := congrFun h i
  unfold meshPoint at hc
  exact Int.cast_injective ((div_left_inj' (by positivity : (n : ℝ) ≠ 0)).mp hc)

theorem lattice_body_limit (e : X ≃ (ι → ℤ)) (S : Set (ι → ℝ))
    (hB : Bornology.IsBounded S) (hM : MeasurableSet S) (hF : volume (frontier S) = 0)
    (D : ℕ → Finset X) (h : ∀ n : ℕ, 0 < n → ∀ z, z ∈ D n ↔ meshPoint e n z ∈ S) :
    Tendsto (fun n => (D n).card / (n : ℝ) ^ Fintype.card ι) atTop (𝓝 (volume.real S)) := by
  refine (tendsto_card_div_pow_atTop_volume S hB hM hF).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  have he : (↑((D n).image (meshPoint e n)) : Set (ι → ℝ)) =
      S ∩ (n : ℝ)⁻¹ • (L : Set (ι → ℝ)) := by
    ext y
    have hy' : y ∈ (n : ℝ)⁻¹ • (L : Set (ι → ℝ)) ↔
        ∀ i, (n : ℝ) * y i ∈ Set.range (algebraMap ℤ ℝ) :=
      mem_smul_span_iff (n := n) (v := y)
    rw [Finset.mem_coe,Finset.mem_image,Set.mem_inter_iff,hy']
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(h n hn z).mp hz,fun i => ⟨e z i,?_⟩⟩
      change (e z i : ℝ) = n * ((e z i : ℝ) / n)
      field_simp
    · rintro ⟨hy,hi⟩
      choose a ha using hi
      have heq : meshPoint e n (e.symm a) = y := by
        funext i
        rw [meshPoint,e.apply_symm_apply,div_eq_iff hn',mul_comm]
        exact ha i
      exact ⟨_,(h n hn _).mpr (heq.symm ▸ hy),heq⟩
  rw [← he,Nat.card_coe_set_eq,Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (meshPoint_injective e hn)]

end SarnakK.KaiForms
