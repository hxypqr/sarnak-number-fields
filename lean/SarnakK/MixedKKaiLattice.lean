module

public import SarnakK.MixedKKaiTransfer
public import SarnakK.RowSignKai

/-!
# Replacing prime weights in the translated and dilated cube domain
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


variable {H : Type} [CommRing H] [Fintype H]
    {B : Finset (𝓞 K)} {ρ : 𝓞 K →+ H} {M : ℝ}
    {f g : 𝓞 K → ℝ}

def weighted (B : Finset (𝓞 K)) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) (f : 𝓞 K → ℝ) : ℝ :=
  ∑ z ∈ latticeDomain K B w b, ∏ u ∈ S,
    f (vertex (𝓞 K) u (b + (classModulus w : 𝓞 K) • z))

theorem weighted_eq (B : Finset (𝓞 K)) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) (f : 𝓞 K → ℝ) :
    weighted B w S b f = classSum B (cubeResidues K w b)
      (fun u t => if u ∈ S then f t else 1) := by
  let A := fun z : CubeSpace (𝓞 K) m => b + (classModulus w : 𝓞 K) • z
  let T := (cubesIn B m).filter (fun x => residueOf K w B m x = cubeResidues K w b)
  let F := fun y : CubeSpace (𝓞 K) m => ∏ v ∈ S, f (vertex (𝓞 K) v y)
  have he : T.image (parameters K B) = (latticeDomain K B w b).image A := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
      obtain ⟨z,hz⟩ := (residueOf_iff K B x b).mp h₂
      exact Finset.mem_image.mpr ⟨z,Finset.mem_preimage.mpr
        (Finset.mem_image.mpr ⟨x,h₁,hz⟩),hz.symm⟩
    intro hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp (Finset.mem_preimage.mp hz)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
      ⟨hx,(residueOf_iff K B x b).mpr ⟨z,hxz⟩⟩,hxz⟩
  rw [classSum,← Finset.sum_filter]
  calc
    _ = ∑ y ∈ (latticeDomain K B w b).image A, F y :=
      (Finset.sum_image (f:=F) (affine_inj K w b).injOn).symm
    _ = ∑ y ∈ T.image (parameters K B), F y := by rw [he]
    _ = ∑ x ∈ T, F (parameters K B x) := Finset.sum_image (parameters_inj K B).injOn
    _ = _ := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.prod_filter]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
      rfl

theorem lattice_transfer (hB : PreservesDiff B ρ) (hm : 2 ≤ m) (w : ℕ)
    (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m)
    (hM : 1 ≤ M) (hf : ∀ x ∈ B, |f x| ≤ M) (hg : ∀ x ∈ B, |g x| ≤ M) :
    |weighted B w S b f - weighted B w S b g| ≤ (S.card:ℝ) *
      (boxUniformity B (2^m-1) (fun x => f x - g x) *
        (Fintype.card H:ℝ)^(m+1) * M^(2^m-1)) := by
  rw [weighted_eq,weighted_eq]
  apply classSum_bound hB hm _ (zero_lt_one.trans_le hM) S
  · intro u t ht
    split_ifs
    · exact hf t ht
    exact (abs_one (α:=ℝ)).le.trans hM
  · intro u t ht
    split_ifs
    · exact hg t ht
    exact (abs_one (α:=ℝ)).le.trans hM
  · intro v hv t
    simp only [ite_eq_left hv]
  intro u hu
  simp only [ite_eq_right hu]

theorem pairSum_eq (B : Finset (𝓞 K)) (w : ℕ) (v : Finset (Fin m))
    (b : CubeSpace (𝓞 K) m) :
    pairSum K B w v b = (weighted B w {v} b principalMangoldt)^2 := by
  simp only [pairSum,weighted,Finset.prod_singleton,sq,Finset.sum_mul_sum,Finset.sum_product]

theorem weighted_single_bound (B : Finset (𝓞 K)) (w : ℕ) (v : Finset (Fin m))
    (b : CubeSpace (𝓞 K) m) (hM : 0 ≤ M) (hf : ∀ x ∈ B, |f x| ≤ M) :
    |weighted B w {v} b f| ≤ (B.card:ℝ)^(m+1)*M := by
  rw [weighted_eq,classSum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b:=∑ _x ∈ cubesIn B m, M) (Finset.sum_le_sum ?_) ?_
  · intro x hx
    split_ifs
    · rw [← Finset.prod_filter]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_singleton]
      exact hf _ ((Finset.mem_filter.mp hx).2 v)
    rwa [abs_zero]
  rw [Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hM
  have h := Finset.card_le_univ (cubesIn B m)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← pow_succ'] at h
  exact_mod_cast h

end SarnakK.PrimeClasses.Kai
