module

public import SarnakK.SignBridgeMass
public import SarnakK.SignBridgeDescent

/-!
# Disjoint boxes for a single alignment class

Every site has at most one address on a fixed residue class of starts.
The superposition argument need only be carried out on the product of
that class and one cube. Nothing relates tests chosen at different starts.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology Hecke WeightedDescent
open scoped NumberField BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable (e : Coordinates K) (P : ℕ) (A : Finset (𝓞 K))

def alignedClass (z : ModRing K P) : Finset (𝓞 K) :=
  A.filter fun n => reduceMod K P n = z

theorem alignedClass_embedding (hP : 0 < P) (z : ModRing K P) :
    Function.Injective (fun u : ↥(alignedClass P A z) × ↥(cube e P) =>
      u.1.val + u.2.val) := by
  rintro ⟨n,i⟩ ⟨m,j⟩ h
  change n.val + i.val = m.val + j.val at h
  have ht := congrArg (reduceMod K P) h
  have hn : reduceMod K P n.val = z := (Finset.mem_filter.mp n.property).2
  have hm : reduceMod K P m.val = z := (Finset.mem_filter.mp m.property).2
  rw [map_add,map_add,hn,hm] at ht
  have hij : i = j := (cube_reduction_bijective e hP).1 (add_left_cancel ht)
  subst j
  exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl

def alignedBands (T : Finset (𝓞 K)) (S : Set Test) (δ : ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  BandSteps (fun u : ↥A × ↥(cube e P) => markAt T (u.1.val + u.2.val))
    (fun u => weight .liouville (u.1.val + u.2.val))
    ((fun φ : Test => fun x : ↥(cube e P) => φ x.val) '' S) δ m ε

theorem markedSignSum_subtype (T : Finset (𝓞 K)) (n : 𝓞 K) (φ : Test) :
    markedSignSum e T P n φ =
      ‖𝔼 x : ↥(cube e P), (markAt T (n+x.val) : ℂ) *
        ((weight .liouville (n+x.val) : ℂ) * φ x.val)‖ := by
  let g (i : 𝓞 K) := (markAt T (n+i) : ℂ) * ((weight .liouville (n+i) : ℂ) * φ i)
  change ‖𝔼 i ∈ cube e P, g i‖ = ‖𝔼 x : ↥(cube e P), g x.val‖
  rw [Finset.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Finset.sum_coe_sort _ g,Fintype.card_coe]

theorem aligned_descent (Q : BallSupply K) {S : Set Test}
    (hS : ∀ φ ∈ S, ∀ j, ‖φ j‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : ℕ in atTop,
      ∀ B : Finset (𝓞 K), B.Nonempty → alignedBands e p B (Q.T p) S δ m ε →
        ∀ φ : 𝓞 K → Test, (∀ n, φ n ∈ S) →
          (∑ n ∈ B, markedSignSum e (Q.T p) p n (φ n)) ≤ B.card * δ := by
  obtain ⟨M,hM,h⟩ := markAt_mean_bound e Q
  obtain ⟨m,ε,hε,hdes⟩ := row_descent_parameters hM hδ
  refine ⟨m,ε,hε,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with p hp hp' B hB hb φ hφ
  letI : Nonempty ↥B := hB.to_subtype
  letI : Nonempty ↥(cube e p) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_cube]
    exact pow_pos hp' _)
  have hres := hdes (fun u : ↥B × ↥(cube e p) => markAt (Q.T p) (u.1.val + u.2.val))
    (fun u => weight .liouville (u.1.val + u.2.val))
    ((fun ψ : Test => fun x : ↥(cube e p) => ψ x.val) '' S)
    (fun _ => markAt_nonneg _ _) (fun _ => abs_weight_le_one _ _) (fun i => hp i.val)
    (by rintro _ ⟨ψ,hψ,rfl⟩ j; exact hS _ hψ _) hb
    (fun i j => φ i.val j.val) (fun i => Set.mem_image_of_mem _ (hφ i.val))
  have hmean : (𝔼 i : ↥B, markedSignSum e (Q.T p) p i.val (φ i.val)) ≤ δ := by
    simp only [markedSignSum_subtype]
    exact hres
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_coe_sort B
    (fun n => markedSignSum e (Q.T p) p n (φ n)),Fintype.card_coe] at hmean
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hB))).mp hmean

theorem sum_aligned_classes (F : 𝓞 K → ℝ) (δ : ℝ)
    (h : ∀ z ∈ A.image (reduceMod K P),
      (∑ n ∈ alignedClass P A z, F n) ≤ (alignedClass P A z).card * δ) :
    (∑ n ∈ A, F n) ≤ A.card * δ := by
  have hm : ∀ n ∈ A, reduceMod K P n ∈ A.image (reduceMod K P) :=
    fun n hn => Finset.mem_image_of_mem _ hn
  have hsum := Finset.sum_fiberwise_of_maps_to hm (fun _ => δ)
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  rw [← Finset.sum_fiberwise_of_maps_to hm F]
  exact (Finset.sum_le_sum h).trans_eq hsum

end SarnakK.OrdinaryLaw
