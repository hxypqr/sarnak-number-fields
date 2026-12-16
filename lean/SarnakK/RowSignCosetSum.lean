module

public import SarnakK.RowSignEdge
public import SarnakK.RowSignKernel
public import SarnakK.RowSignZero

/-!
# From directional lattice sums to residue slices
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField PrimeTransfer

theorem restrictedCubeSum_full {A G : Type} [AddCommGroup A] [AddCommGroup G]
    [Fintype G] {B : Finset A} {ρ : A →+ G} (hB : PreservesDiff B ρ)
    (s : ℕ) (f : A → ℂ) :
    restrictedCubeSum B (List.replicate s ⊤) f = complexCubeSum B s f := by
  have hc : Fintype.card ↥(⊤ : AddSubgroup G) = Fintype.card G :=
    Fintype.card_congr AddSubgroup.topEquiv.toEquiv
  have he := restrictedCubeSum_replicate hB ⊤ s f
  rwa [AddSubgroup.comap_top,hc,subgroupCube_complex_sum,complexVertexSum_extendZero hB,
    ← pow_succ',mul_div_cancel₀ _ (by positivity)] at he

variable {K : Type} [Field K] [NumberField K] {B : Finset (𝓞 K)} {q : ℕ} {p : 𝓞 K}

theorem sliceProjection_comap (hq : Ideal.absNorm (Ideal.span {p}) ∣ q) :
    (sliceProjection hq).ker.comap (reduceMod K q).toAddMonoidHom =
      (Ideal.span {p}).toAddSubgroup := by
  ext x
  change sliceProjection hq (reduceMod K q x) = 0 ↔ x ∈ Ideal.span {p}
  exact Ideal.Quotient.eq_zero_iff_mem

variable [Fintype (ModRing K q)] [Fintype (LatticeClass p)]

theorem subgroupCube_slices (hB : PreservesDiff B (reduceMod K q).toAddMonoidHom)
    (hp : p ≠ 0) (hq : Ideal.absNorm (Ideal.span {p}) ∣ q) (s : ℕ) (f : 𝓞 K → ℂ) :
    subgroupCube (List.replicate s (sliceProjection hq).ker)
        (extendZero B (reduceMod K q).toAddMonoidHom f) =
      𝔼 r : LatticeClass p, complexCubeSum (sliceSupport B p r) s
        (fun u => f (slicePoint B p r u)) / (Fintype.card ↥(sliceProjection hq).ker : ℝ)^(s+1) := by
  let b (r : LatticeClass p) := reduceMod K q (sliceOrigin B p r)
  have hb (r : LatticeClass p) : sliceProjection hq (b r) = r := sliceOrigin_mk B p r
  rw [subgroupCube_coset _ b hb]
  refine Finset.expect_congr rfl fun r _ => ?_
  unfold b
  rw [sliceExtend_eq hq hB hp,subgroupCube_complex_sum,
    complexVertexSum_extendZero (sliceSupport_preserves hq hB hp r)]

theorem restrictedCubeSum_slices (hB : PreservesDiff B (reduceMod K q).toAddMonoidHom)
    (hp : p ≠ 0) (hq : Ideal.absNorm (Ideal.span {p}) ∣ q) (s : ℕ) (f : 𝓞 K → ℂ) :
    restrictedCubeSum B (List.replicate s (Ideal.span {p}).toAddSubgroup) f =
      ∑ r : LatticeClass p, complexCubeSum (sliceSupport B p r) s
        (fun u => f (slicePoint B p r u)) := by
  let b (r : LatticeClass p) := reduceMod K q (sliceOrigin B p r)
  have hb (r : LatticeClass p) : sliceProjection hq (b r) = r := sliceOrigin_mk B p r
  have he := Fintype.card_congr (cosetEquiv _ b hb)
  rw [Fintype.card_prod] at he
  have hQ : (Fintype.card (ModRing K q) : ℝ) = (Fintype.card (LatticeClass p) : ℝ) *
      (Fintype.card ↥(sliceProjection hq).ker : ℝ) := by exact_mod_cast he.symm
  rw [← sliceProjection_comap hq,restrictedCubeSum_replicate hB,subgroupCube_slices hB hp,
    Fintype.expect_eq_sum_div_card,← Finset.sum_div,hQ,pow_succ]
  have hc : (Fintype.card (LatticeClass p) : ℝ) ≠ 0 := by positivity
  have hk : (Fintype.card ↥(sliceProjection hq).ker : ℝ) ≠ 0 := by positivity
  field_simp

omit [Fintype (ModRing K q)] in
theorem restrictedCubeSum_cube_slices (e : Coordinates K) (N : ℕ)
    (hp : p ≠ 0) (s : ℕ) (f : 𝓞 K → ℂ) :
    restrictedCubeSum (cube e N) (List.replicate s (Ideal.span {p}).toAddSubgroup) f =
      ∑ r : LatticeClass p, complexCubeSum (sliceSupport (cube e N) p r) s
        (fun u => f (slicePoint (cube e N) p r u)) := by
  let I := Ideal.span {p}
  have hn : 0 < Ideal.absNorm I := by
    rw [Nat.pos_iff_ne_zero,Ne,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot]
    exact hp
  let Q := Ideal.absNorm I * (2*N+1)
  have hQ : 0 < Q := Nat.mul_pos hn (Nat.succ_pos _)
  have hh : 2*N ≤ Q := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hn)
  have := modRing_finite K hQ
  let _ := Fintype.ofFinite (ModRing K Q)
  exact restrictedCubeSum_slices (preservesDiff_cube e hh) hp (dvd_mul_right _ _) s f

end SarnakK
