module

public import SarnakK.RowSignCube

/-!
# Iterated transverse batches of Gowers directions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {G ι β γ : Type} [AddCommGroup G]

/-- Common intersections from disjoint batches must be transverse.
For ideals this follows from coprimality of disjoint products. -/
def BatchTransverse (H : ι → AddSubgroup G) : Prop :=
  ∀ s t : Finset ι, Disjoint s t →
    (⨅ i ∈ s, H i) ⊔ (⨅ i ∈ t, H i) = ⊤

theorem BatchTransverse.pairwise {H : ι → AddSubgroup G} (ht : BatchTransverse H) :
    Pairwise fun i j => H i ⊔ H j = ⊤ := by
  intro i j hij
  simpa using ht {i} {j} (by simpa using hij)

theorem BatchTransverse.intersections {H : ι → AddSubgroup G} (ht : BatchTransverse H)
    [Fintype γ] (e : β × γ ≃ ι) : BatchTransverse (fun b => ⨅ c, H (e (b,c))) := by
  let S (s : Finset β) := (s ×ˢ (Finset.univ : Finset γ)).map e.toEmbedding
  have he (s : Finset β) :
      (⨅ b ∈ s, ⨅ c, H (e (b,c))) = ⨅ i ∈ S s, H i := by
    apply le_antisymm
    · refine le_iInf fun i => le_iInf fun hi => ?_
      obtain ⟨⟨b,c⟩,hm,rfl⟩ := Finset.mem_map.mp hi
      exact iInf₂_le_of_le b (Finset.mem_product.mp hm).1 (iInf_le _ c)
    · refine le_iInf fun b => le_iInf fun hb => le_iInf fun c => ?_
      exact iInf₂_le (e (b,c))
        (Finset.mem_map.mpr ⟨(b,c),Finset.mem_product.mpr ⟨hb,Finset.mem_univ _⟩,rfl⟩)
  intro s t hst
  rw [he,he]
  apply ht
  rw [Finset.disjoint_left]
  intro i hs ht'
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨v,hv,hve⟩ := Finset.mem_map.mp ht'
  obtain rfl := e.injective hve
  exact Finset.disjoint_left.mp hst (Finset.mem_product.mp hu).1 (Finset.mem_product.mp hv).1

variable [Fintype G]

/-- Shrink the first n directions to the common intersection and
average the last over the transverse subgroups. -/
theorem subgroupCube_single_batch [Fintype ι] [Nonempty ι]
    (n : ℕ) (H : ι → AddSubgroup G) (ht : Pairwise fun i j => H i ⊔ H j = ⊤)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i, subgroupCube (List.replicate (n+1) (H i)) f) ≤
      (𝔼 y : G, subgroupCube (List.replicate n (⨅ i, H i)) (multiplicativeDiff f y)) +
        1 / (Fintype.card ι : ℝ) := by
  rw [← subgroupCube_top]
  refine le_trans ?_ (subgroupCube_last_average _ H ht f hf)
  refine Finset.expect_le_expect fun i _ => ?_
  rw [List.replicate_add,List.replicate_one]
  exact subgroupCube_anti _ _ (iInf_le H i) _

/-- Each of n+1 stages incurs at most 1/J. The proof uses only
transversality of disjoint intersections and finite averaging. -/
theorem subgroupCube_batch [Fintype ι] {J n : ℕ} (hj : 0 < J)
    (H : ι → AddSubgroup G) (hcard : Fintype.card ι = J^(n+1)) (ht : BatchTransverse H)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i, subgroupCube (List.replicate (n+1) (H i)) f) ≤
      gowersPower n f + ((n:ℝ)+1) / (J:ℝ) := by
  induction n generalizing ι f with
  | zero =>
    have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
    simpa only [gowersPower,List.replicate_one,subgroupCube_one,hcard,Nat.cast_zero,
      zero_add,pow_one] using subgroupEnergy_average H ht.pairwise f hf
  | succ n ih =>
    let B := Fin (J^(n+1))
    have : Nonempty B := Fin.pos_iff_nonempty.mp (by positivity)
    have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hj
    let e : B × Fin J ≃ ι := Fintype.equivOfCardEq (by
      unfold B
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hcard,pow_succ J (n+1)])
    let K (b : B) := ⨅ c, H (e (b,c))
    have hp (b : B) : Pairwise fun i j => H (e (b,i)) ⊔ H (e (b,j)) = ⊤ := by
      intro i j hij
      exact ht.pairwise (fun hij' => hij (congrArg Prod.snd (e.injective hij')))
    rw [← Fintype.expect_equiv e (fun z => subgroupCube (List.replicate (n.succ+1)
      (H (e z))) f) _ (fun _ => rfl),← Finset.univ_product_univ,Finset.expect_product]
    refine (Finset.expect_le_expect (fun b _ => subgroupCube_single_batch (n+1)
      (fun c => H (e (b,c))) (hp b) f hf)).trans ?_
    rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_comm,Fintype.card_fin,
      gowersPower]
    have hi (y : G) := ih K (Fintype.card_fin _) (ht.intersections e)
      (multiplicativeDiff f y) (subgroup_diff_unit f hf y)
    refine (add_le_add_left (Finset.expect_le_expect (fun y _ => hi y)) _).trans_eq ?_
    rw [Finset.expect_add_distrib,Fintype.expect_const,Nat.cast_succ]
    ring

end SarnakK
