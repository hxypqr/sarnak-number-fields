module

public import SarnakK.LawEntropyState
public import SarnakK.RowEnclosure
public import SarnakK.TimedBoxMass
public import SarnakK.TimedExchange
public import SarnakK.TimedResidue

/-!
# Entropy windows obtained by one integral change of coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

/-- The scale a is a product of nominal generators and unit corrections.
In the coordinates before applying a, the sites differ from a cube
of radius L by at most one lattice layer. -/
structure WindowShape (e : Coordinates K) (A : EntropyWindow e R U) (a : 𝓞 K)
    (r : ℝ) (L : ℕ) : Prop where
  nonzero : a ≠ 0
  positive : 0 < r
  region : A.region = timeMul e a '' closedBall (0 : E) r
  outer : ∀ i, ∃ t : E, ‖t‖ ≤ (L : ℝ) + 1 ∧ timeMul e a t = rawTime e (A.site i)
  inner : ∀ x t, ‖t‖ ≤ (L : ℝ) - 1 → timeMul e a t = rawTime e x → ∃ i, A.site i = x
  card : Fintype.card A.V = Ideal.absNorm (Ideal.span {a}) * (2*L + 1)^dK

theorem timeMul_one_apply (e : Coordinates K) (x : E) : timeMul e 1 x = x := by
  simpa only [Nat.cast_one,one_smul] using timeMul_natCast e 1 x

theorem WindowShape.initial {A : EntropyWindow e R U} {L : ℕ} {r : ℝ}
    (hr : 0 < r) (hreg : A.region = closedBall (0 : E) r)
    (hs : ∀ x, (∃ i, A.site i = x) ↔ x ∈ centredBox e (L : ℝ)) :
    WindowShape e A 1 r L := by
  refine ⟨one_ne_zero,hr,?_,?_,?_,?_⟩
  · rw [hreg,show ⇑(timeMul e (1:𝓞 K)) = id from funext (timeMul_one_apply e),Set.image_id]
  · intro i
    have h := (raw_centred e (Nat.cast_nonneg L) _).mp ((hs (A.site i)).mp ⟨i,rfl⟩)
    exact ⟨_, h.trans (le_add_of_nonneg_right zero_le_one), timeMul_one_apply e _⟩
  · intro x t ht he
    rw [timeMul_one_apply] at he
    exact (hs x).mpr ((raw_centred e (Nat.cast_nonneg L) x).mpr
      (he ▸ (ht.trans (sub_le_self _ zero_le_one))))
  · let f : A.V → ↥(centredBox e (L : ℝ)) := fun i => ⟨A.site i,(hs _).mp ⟨i,rfl⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨fun i j h => A.injective (congrArg Subtype.val h),fun x => ?_⟩
      obtain ⟨i,hi⟩ := (hs x.val).mpr x.property
      exact ⟨i,Subtype.ext hi⟩
    rw [Fintype.card_congr (Equiv.ofBijective f hf),Fintype.card_coe,
      centredBox_card,Nat.floor_natCast,Ideal.span_singleton_one,Ideal.absNorm_top,one_mul]

end SarnakK.OrdinaryLaw
