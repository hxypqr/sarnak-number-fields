module

public import SarnakK.RowSignBatch
public import SarnakK.RowSignCoset
public import SarnakK.RaisingBridgeOrigins
public import SarnakK.LatticeMean

/-!
# Transversality and fiber counts for principal ideal slices
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField PrimeTransfer

/-- Disjoint batches of pairwise coprime ideals retain transverse kernels
in every common finite quotient. -/
theorem BatchTransverse.ideal {R ι : Type} [CommRing R] (q : Ideal R) (p : ι → Ideal R)
    (hq : ∀ i, q ≤ p i) (hp : Pairwise fun i j => IsCoprime (p i) (p j)) :
    BatchTransverse (fun i => (Ideal.Quotient.factor (hq i)).toAddMonoidHom.ker) := by
  intro s t hst
  have hc : IsCoprime (⨅ i ∈ s, p i) (⨅ i ∈ t, p i) := by
    refine Ideal.isCoprime_biInf (s := t) fun j hj => IsCoprime.symm ?_
    refine Ideal.isCoprime_biInf (s := s) fun i hi => hp ?_
    exact fun he => Finset.disjoint_left.mp hst (he.symm ▸ hi) hj
  obtain ⟨a,ha,b,hb,hab⟩ := Ideal.isCoprime_iff_exists.mp hc
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  have he (u : Finset ι) {z : R} (hz : z ∈ ⨅ i ∈ u, p i) :
      Ideal.Quotient.mk q (z*y) ∈ ⨅ i ∈ u, (Ideal.Quotient.factor
        (hq i)).toAddMonoidHom.ker := by
    refine AddSubgroup.mem_iInf.mpr fun i => AddSubgroup.mem_iInf.mpr fun hi => ?_
    change Ideal.Quotient.mk (p i) (z*y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (p i).mul_mem_right y (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hz i) hi)
  exact AddSubgroup.mem_sup.mpr ⟨_,he s ha,_,he t hb,by rw [← map_add,← add_mul,hab,one_mul]⟩

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {p : 𝓞 K}

/-- Divisibility of the scalar modulus by the ideal norm suffices. -/
theorem slice_modulus (h : Ideal.absNorm (Ideal.span {p}) ∣ q) :
    Ideal.span {(q : 𝓞 K)} ≤ Ideal.span {p} := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  obtain ⟨m,hm⟩ := h
  rw [hm,Nat.cast_mul]
  exact (Ideal.span {p}).mul_mem_right _ (Ideal.absNorm_mem _)

def sliceProjection (h : Ideal.absNorm (Ideal.span {p}) ∣ q) :
    ModRing K q →+ LatticeClass p :=
  (Ideal.Quotient.factor (slice_modulus h)).toAddMonoidHom

theorem sliceProjection_mk (h : Ideal.absNorm (Ideal.span {p}) ∣ q) (x : 𝓞 K) :
    sliceProjection h (reduceMod K q x) = latticeClass p x := rfl

theorem sliceProjection_batch {ι : Type} (P : ι → 𝓞 K)
    (hq : ∀ i, Ideal.absNorm (Ideal.span {P i}) ∣ q)
    (hp : Pairwise fun i j => IsCoprime (Ideal.span {P i}) (Ideal.span {P j})) :
    BatchTransverse (fun i => (sliceProjection (hq i)).ker) :=
  BatchTransverse.ideal _ _ (fun i => slice_modulus (hq i)) hp

theorem sliceProjection_card [Fintype (ModRing K q)] [Fintype (LatticeClass p)]
    (h : Ideal.absNorm (Ideal.span {p}) ∣ q) :
    Ideal.absNorm (Ideal.span {p}) * Fintype.card ↥(sliceProjection h).ker =
      q ^ Module.finrank ℚ K := by
  let b (r : LatticeClass p) := reduceMod K q (Quotient.out r)
  have hb (r : LatticeClass p) : sliceProjection h (b r) = r := Ideal.Quotient.mk_out r
  have he := Fintype.card_congr (cosetEquiv _ b hb)
  rw [Fintype.card_prod,card_modRing] at he
  exact (congrArg (· * _) (ideal_quotient_card (Ideal.span {p}))).symm.trans he

end SarnakK
