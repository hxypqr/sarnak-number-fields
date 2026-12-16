module

public import SarnakK.HeckeBridgeRelativeLog
public import SarnakK.HeckeBridgeRelativeSolution
public import SarnakK.HeckeBridgeTransportBase

/-!
# Graded polynomial coordinates and their zero-extended lifts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

variable {b j l m : ℕ}

namespace Arithmetic

theorem point_degree (h : F.Arithmetic) (hx : x ∈ S.image) (a : F.I) :
    (Terms.monomials e (F.baseWeight a)).Spans (fun t => F.logPoint (x t) a) := by
  obtain ⟨f,hf,he⟩ := hx
  simp only [← he,F.logPoint_map]
  exact h.logarithm_degree hf (.inl a)

def field (h : F.Arithmetic) (x : 𝓞 K → B) : Fields e s F.I :=
  if hx : x ∈ S.image then
    ⟨fun t => F.logPoint (x t),fun i => (h.point_degree hx i).raise (F.base_bound i)⟩
  else 0

theorem field_val (h : F.Arithmetic) (hx : x ∈ S.image) (t : 𝓞 K) :
    (h.field x).val t = F.logPoint (x t) := by
  rw [field,dite_eq_left hx]

theorem field_graded (h : F.Arithmetic) (hx : x ∈ S.image) :
    Fields.Graded (h.field x) F.baseWeight := by
  intro i
  simp only [h.field_val hx]
  exact h.point_degree hx i

theorem graded_sub (h : F.Arithmetic) (hx : x ∈ S.image) (hy : y ∈ S.image) :
    Fields.Graded (h.field x - h.field y) F.baseWeight := by
  intro i
  change (Terms.monomials e (F.baseWeight i)).Spans
    (fun t => (h.field x).val t i - (h.field y).val t i)
  simpa only [sub_eq_add_neg,neg_one_mul] using
    (h.field_graded hx i).plus ((h.field_graded hy i).scalar (-1))

def raised (h : F.Arithmetic) (z : Fields e s F.I) : 𝓞 K → B :=
  fun t => S.φ (h.exponential (z.val t))

theorem raised_path (h : F.Arithmetic) {z : Fields e s F.I}
    (hz : Fields.Graded z F.baseWeight) :
    (fun t => h.exponential (z.val t)) ∈ S.paths := by
  apply h.approximate_path (v := fun t => F.zeroExtend (z.val t)) _ s
  rintro (i|i)
  · exact hz i
  exact Terms.monomial_constant e _ 0

theorem raised_mem (h : F.Arithmetic) {z : Fields e s F.I}
    (hz : Fields.Graded z F.baseWeight) : h.raised z ∈ S.image :=
  project_mem (h.raised_path hz)

theorem raised_val (h : F.Arithmetic) (z : Fields e s F.I) (t : 𝓞 K) :
    F.logPoint (h.raised z t) = z.val t := by
  rw [raised,F.logPoint_map,h.principal_exp]

theorem raised_field (h : F.Arithmetic) {z : Fields e s F.I}
    (hz : Fields.Graded z F.baseWeight) : h.field (h.raised z) = z := by
  apply Subtype.ext
  funext t
  rw [h.field_val (h.raised_mem hz),h.raised_val]

end Arithmetic
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
