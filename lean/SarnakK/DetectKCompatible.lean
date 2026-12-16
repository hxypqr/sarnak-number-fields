module

public import SarnakK.DetectKDistance

/-!
# The quotient chain distance is a compatible metric
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Topology
open scoped Classical BigOperators Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

variable {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M) (hg : X.ExactGrid)

namespace CentralData

local notation "Q" => X.G ⧸ X.lattice

theorem quotient_lower {u v : Q} {a : ℝ}
    (h : ∀ x y : X.G, (x : Q) = u → (y : Q) = v → a ≤ (A.secondGauge hg).δ x y) :
    a ≤ A.secondQuotient hg u v := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective v
  refine le_csInf ⟨_,x,y,rfl,rfl,rfl⟩ ?_
  rintro _ ⟨a,b,ha,hb,rfl⟩
  exact h a b ha hb

theorem quotient_upper (x y : X.G) :
    A.secondQuotient hg x y ≤ (A.secondGauge hg).δ x y := by
  let _ := (A.secondGauge hg).metric
  refine csInf_le ⟨0,?_⟩ ⟨x,y,rfl,rfl,rfl⟩
  rintro _ ⟨a,b,_,_,rfl⟩
  exact dist_nonneg (x := a) (y := b)

theorem quotient_self (u : Q) : A.secondQuotient hg u u = 0 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
  exact le_antisymm ((A.quotient_upper hg x x).trans_eq ((A.secondGauge hg).delta_self x))
    (A.second_nonneg hg _ _)

theorem quotient_comm (u v : Q) :
    A.secondQuotient hg u v = A.secondQuotient hg v u := by
  have h (a b : Q) : A.secondQuotient hg a b ≤ A.secondQuotient hg b a := by
    apply A.quotient_lower hg
    rintro x y rfl rfl
    exact (A.quotient_upper hg y x).trans_eq ((A.secondGauge hg).delta_comm y x)
  exact le_antisymm (h u v) (h v u)

theorem quotient_triangle (u v w : Q) :
    A.secondQuotient hg u w ≤ A.secondQuotient hg u v + A.secondQuotient hg v w := by
  rw [← sub_le_iff_le_add]
  apply A.quotient_lower hg
  rintro x y rfl rfl
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply A.quotient_lower hg
  rintro z t he rfl
  have h : (↑(t*(z⁻¹*y)) : Q) = t := QuotientGroup.mk_mul_of_mem t (QuotientGroup.eq.mp he)
  rw [sub_le_iff_le_add,add_comm,← h]
  refine (A.quotient_upper hg _ _).trans
    (((A.secondGauge hg).delta_triangle _ y _).trans (add_le_add le_rfl ?_))
  simpa only [mul_inv_cancel_left] using ((A.secondGauge hg).right z t (z⁻¹*y)).le

theorem quotient_open (U : Set Q) : letI := X.euclidean
    IsOpen U ↔ ∀ u ∈ U, ∃ ε > 0, ∀ v, A.secondQuotient hg u v < ε → v ∈ U := by
  let _ := X.euclidean
  rw [← (QuotientGroup.isQuotientMap_mk X.lattice).isOpen_preimage,A.dist_open hg]
  constructor
  · intro h u hu
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨ε,hε,he⟩ := h x hu
    refine ⟨ε,hε,?_⟩
    intro v hv
    by_contra hn
    refine (not_le.mpr hv) (A.quotient_lower hg ?_)
    intro y z hy hz
    by_contra! hlt
    have ht : (A.secondGauge hg).δ x (z*(y⁻¹*x)) < ε := by
      simpa only [mul_inv_cancel_left] using
        ((A.secondGauge hg).right y z (y⁻¹*x)).trans_lt hlt
    have hh : (↑(z*(y⁻¹*x)) : Q) ∈ U := he _ ht
    rw [QuotientGroup.mk_mul_of_mem _ (QuotientGroup.eq.mp hy),hz] at hh
    exact hn hh
  intro h x hx
  obtain ⟨ε,hε,he⟩ := h _ hx
  exact ⟨ε,hε,fun y hy => he _ ((A.quotient_upper hg x y).trans_lt hy)⟩

theorem quotient_eq (u v : Q) (h : A.secondQuotient hg u v = 0) : u = v := by
  let _ := X.euclidean
  let _ := X.euclidean_t2
  let _ := A.group_topology
  let _ := A.discrete_lattice hg
  let _ : T1Space Q := QuotientGroup.t1Space_iff.mpr Subgroup.isClosed_of_discreteTopology
  by_contra hne
  obtain ⟨ε,hε,he⟩ := (A.quotient_open hg {v}ᶜ).mp isClosed_singleton.isOpen_compl u hne
  exact he v (h.trans_lt hε) rfl

@[instance_reducible] def quotientMetric : letI := X.euclidean; MetricSpace Q :=
  letI := X.euclidean
  MetricSpace.ofDistTopology _ (A.quotient_self hg) (A.quotient_comm hg)
    (A.quotient_triangle hg) (A.quotient_open hg) (A.quotient_eq hg)

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
