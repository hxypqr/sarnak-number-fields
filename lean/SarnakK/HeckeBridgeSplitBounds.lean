module

public import SarnakK.HeckeBridgeSplitAction
public import SarnakK.HeckeBridgeHomogeneousBounds

/-!
# Size control for rational homogeneous projections and chosen coordinate sections
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

variable {I : Type} {D : ℕ → Type} [Fintype I] [∀ j, Fintype (D j)]

namespace Fields

def Small (x : Fields e s I) (N R W : ℕ) : Prop :=
  ∀ t, ‖rawTime e t‖ ≤ (R:ℝ)*N → ∀ a, |x.val t a| ≤ W

def Rational (x : Fields e s I) (q : ℕ) : Prop := ∀ t i, Denom q (x.val t i)

end Fields

namespace SplitFrame
variable {L : SplitFrame I D} {x : Fields e s I} {y : Rows e s D} {R : ℕ}

structure Controlled (L : SplitFrame I D) (s C : ℕ) : Prop where
  pos : 0 < C
  card : Fintype.card (D 0) ≤ C
  read : ∀ j ≤ s, ∀ (x : I → ℝ) (r : ℝ), 0 ≤ r → (∀ i, |x i| ≤ r) → ∀ a, |L.read j x a| ≤ C*r
  write : ∀ j ≤ s, ∀ (x : D j → ℝ) (r : ℝ), 0 ≤ r → (∀ i, |x i| ≤ r) → ∀ a, |L.write j x a| ≤ r
  denominator : ∀ j ≤ s, ∀ (x : I → ℝ) (q : ℕ), (∀ i, Denom q (x i)) →
    ∀ a, Denom (C*q) (L.read j x a)
  lattice : ∀ j ≤ s, ∀ (x : D j → ℝ) (q : ℕ), (∀ i, Denom q (x i)) →
    ∀ a, Denom q (L.write j x a)

def readBound (s C : ℕ) := C * blendNorm s
def writeBound (d s R : ℕ) := (s+1) * boxNat s d R
def readDen (s C : ℕ) := C * blendDen s

local notation "dK" => Module.finrank ℚ K

theorem Controlled.read_small (hc : L.Controlled s C)
    (hx : Fields.Small x N (componentRadius e s) W) :
    (Rows.jet e s D).Small N (readBound s C * W) (L.records e s x) := by
  intro j a t ht
  change (N:ℝ)^j * |L.read j (Fields.extract e s j I x t) a| ≤ _
  rcases le_or_gt j s with hj|hj
  · have h : ∀ i, |((N:ℝ)^j • Fields.extract e s j I x t) i| ≤ W * (blendNorm s:ℝ) := by
      intro i
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)^j)]
      exact part_size (Fields.polynomial x i) hj (Nat.cast_nonneg W) (fun b hb => hx b hb i) ht
    have h' := hc.read j hj _ _ (by positivity) h a
    rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)^j)] at h'
    exact h'.trans_eq (by simp only [readBound,Nat.cast_mul]; ring)
  simp [Fields.vanish x hj]
  positivity

theorem Controlled.read_rational (hc : L.Controlled s C)
    (hx : Fields.Rational x q) :
    (Rows.jet e s D).Rational (readDen s C * q) (L.records e s x) := by
  intro j a t
  change Denom _ (L.read j (Fields.extract e s j I x t) a)
  rcases le_or_gt j s with hj|hj
  · rw [readDen,mul_assoc,mul_comm (blendDen s)]
    exact hc.denominator j hj _ _ (fun i =>
      part_rational (f := fun t => x.val t i) (fun t => hx t i) hj t) a
  exact ⟨0,by simp [Fields.vanish x hj]⟩

omit [Fintype I] in
theorem Controlled.write_small (hc : L.Controlled s C) (hN : 0 < N)
    (hy : (Rows.jet e s D).Small N W y) :
    Fields.Small (L.realize e s y) N R (writeBound dK s R * W) := by
  intro t ht a
  change |(∑ j ∈ Finset.range (s+1), L.write j (y.val j t)) a| ≤ _
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (j) (hj : j ∈ Finset.range (s+1)) :
      |L.write j (y.val j t) a| ≤ boxNat s dK R * (W:ℝ) := by
    have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact hc.write j hl _ _ (by positivity)
      (fun b => (Rows.form y j b).growth hl hN (hy j b) ht) a
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,writeBound,Nat.cast_mul,Nat.cast_mul,mul_assoc]

omit [Fintype I] in
theorem Controlled.write_rational (hc : L.Controlled s C)
    (hy : (Rows.jet e s D).Rational q y) :
    Fields.Rational (L.realize e s y) q := by
  intro t a
  change Denom _ ((∑ j ∈ Finset.range (s+1), L.write j (y.val j t)) a)
  rw [Finset.sum_apply]
  apply denom_of_cong (m := 0)
  apply Cong.sum
  intro j hj
  obtain ⟨v,hv⟩ := hc.lattice j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    (y.val j t) q (fun b => hy j b t) a
  exact Cong.same hv

end SplitFrame
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
