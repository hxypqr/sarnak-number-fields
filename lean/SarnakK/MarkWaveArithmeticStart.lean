module

public import SarnakK.MarkWaveGaugeWitness
public import SarnakK.MarkWaveArithmeticDown

/-!
# The range approximation problem reduced to rational subgroups

All requirements at the root of the induction and at its central
quotients follow from the uniform order, coordinate law and metric
bounds. The remaining subgroup estimate is uniform in lattice
dimension and in the test family.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {k s : ℕ} {a : CompactGauge X k}

namespace CompactGauge.Model

theorem lattice (h : a.Model s k) : LatticeBound X.coord X.lattice 1 := by
  refine ⟨fun x hx i => ?_,fun x hx => (h.integral x).mpr ?_⟩
  · rw [Nat.cast_one,one_mul]
    exact (h.integral x).mp hx i
  simpa only [Nat.cast_one,one_mul] using hx

theorem diameter (h : a.Model s k) :
    let _ := a.toGauge.metric
    ∀ x y : X.G, dist x y ≤ 1 := by
  intro _ x y
  exact (a.toGauge.delta_le _ _).trans (h.bounded _)

theorem representatives (a : CompactGauge X k) (hk : 0 < k) (x : X.G) :
    ∃ y : X.G, ∃ z ∈ X.lattice, x = y*z ∧ ‖X.coord y‖ ≤ k := by
  obtain ⟨y,hy,hy'⟩ := a.lift (QuotientGroup.mk x)
  exact ⟨y,y⁻¹*x,QuotientGroup.eq.mp hy,(mul_inv_cancel_left _ _).symm,
    hy'.trans (by exact_mod_cast hk)⟩

end CompactGauge.Model

theorem Witness.weight_positive {U : Finset Letter}
    {M : ∀ b ∈ U, Realization b.data} (hp : ∀ b ∈ U, 0 < b.data.degree) (z : Witness e U) :
    ∀ i, 0 < (asGroupPath M z).space.degree i := by
  obtain ⟨t,a,ha,x,hx⟩ := z
  cases t with
  | none => exact fun i => Fin.elim0 i
  | some i =>
    exact fun j => (hp i.val i.property).trans_le ((M i.val i.property).degree_le j)

theorem Witness.product_positive {U : Finset Letter} {m : ℕ} {M : ∀ b ∈ U, Realization b.data}
    (hp : ∀ b ∈ U, 0 < b.data.degree) (z : Fin m → Witness e U) (hm : 0 < m) :
    ∀ i, 0 < (productPath M z hm).space.degree i :=
  fun i => (z i.1).weight_positive (M := M) hp i.2

namespace Order

variable {Ψ : Presentation → ℕ → Prop} {R : Realizes Ψ} {A : BallSupply K}

theorem initial (H : Order R s) (h : Sized R) (e : Coordinates K) :
    H.Initial h (Bundle.RationalFlag e (s^2)) := by
  intro b u v w m n U hb hU hw hu z hm hm' a inst _
  have hk : 0 < entryCost b u v := by unfold entryCost; omega
  let F := H.flag h hb hU hw hu z hm hm'
  have hh := H.gauge_model h hb hU hw z hm
  change F.Arithmetic
  refine ⟨hk,?_,hh.law,⟨1,hk,by decide,hh.lattice⟩,
    CompactGauge.Model.representatives a hk,hh.diameter,hh.upper hk,
    hh.law.metric_lower F.card a.toGauge hh.lower⟩
  rintro (i|j)
  · exact Witness.product_positive (M := fun a ha => R a.data w (hU a ha))
      (fun a ha => H.positive _ _ (hU a ha)) z hm i
  exact (H.positive _ _ hb).trans_le ((R _ _ hb).degree_le j)

theorem starts_of_proper (H : Order R s) (h : Sized R)
    (hp : Bundle.Tag.Proper (Bundle.RationalFlag e (s^2)) A) :
    Starts A e h :=
  starts (H.initial h e) (Bundle.RationalFlag.closed _ _) hp

theorem rows_of_proper (H : Order R s) (h : Sized R)
    (hp : Bundle.Tag.Proper (Bundle.RationalFlag e (s^2)) A)
    {T : Finset Letter} {u : ℕ} (hT : Presented Ψ T u)
    (hprobe : RangeProbeOn A e (weightedWaves e T (profile R hT)) (Presented Ψ)) :
    RangeRows A e (weightedWaves e T (profile R hT)) :=
  (H.starts_of_proper h hp).rows hT hprobe

end Order
end SarnakK.PrimeTransfer.MarkWave
