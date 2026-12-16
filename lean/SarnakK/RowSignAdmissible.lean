module

public import SarnakK.RowSignDyadic
public import SarnakK.SignBridgeStep
public import SarnakK.SignBridgeRange
public import SarnakK.SignBridgeCarrier

/-!
# Simultaneous arithmetic admissibility of the two auxiliary bands
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {P i H : ℕ} {Ω F S T : Finset (𝓞 K)}

theorem auxiliary_apart (U : AuxiliaryBands Bool H T) (a : Bool) :
    Apart (U.P a) T := by
  intro p hp q hq he
  have h := (U.top a p hp q hq).sup_eq
  rw [he,sup_idem] at h
  exact (Ideal.isPrime_of_prime (U.prime a _ hp)).ne_top h

theorem auxiliary_layers (U : AuxiliaryBands Bool H T)
    (ht : ∀ t ∈ T, Prime (Ideal.span {t})) (hf : F ⊆ S) (hΩ : S ⊆ Ω) :
    Layers Ω (U.P false) (U.P true) T F S := by
  refine ⟨U.present _,U.present _,U.prime _,U.prime _,ht,?_,U.comparable _,?_,
    auxiliary_apart U _,auxiliary_apart U _,hf,hΩ⟩
  · intro x hx y hy he
    have hi : U.index false ⟨x,hx⟩ = U.index false ⟨y,hy⟩ := U.separated he
    exact congrArg (fun z : U.Label => z.2.val) hi
  · intro x hx y hy he
    exact U.distinct (by decide : false ≠ true) ⟨x,hx⟩ ⟨y,hy⟩ (U.separated he.symm)

theorem dyadic_layers (Q U : BallSupply K) (D : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ i : ↥(candidateRange D P), ∀ {Ω F S : Finset (𝓞 K)},
    F ⊆ S → S ⊆ Ω →
      Layers Ω (U.T (2^i.val)) (U.T (2^(i.val-bandIndex P))) (Q.T P) F S := by
  filter_upwards [auxiliary_range U.T U.lower U.inj U.bounds (2*D),
    bandIndex_large.eventually (eventually_gt_atTop 0)] with P hp hl i Ω F S hf hΩ
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp i.property
  rw [← mul_assoc,mul_comm D 2] at hb
  let j : Bool → ℕ := fun b => if b then i.val-bandIndex P else i.val
  have hinj : Function.Injective j := by
    intro x y h
    cases x <;> cases y <;> simp [j] at h ⊢ <;> omega
  have hidx : ∀ b, bandIndex P ≤ j b ∧ j b ≤ 2*D*bandIndex P := by
    intro b
    cases b <;> simp [j] <;> omega
  obtain ⟨V,hV,_⟩ := hp (Q.T P) (fun y hy => ⟨(Q.bounds _ _ hy).1,(Q.bounds _ _ hy).2.1⟩)
    0 j hinj hidx
  have h := auxiliary_layers V (fun t ht => (Q.bounds _ _ ht).1) hf hΩ
  rw [hV false,hV true] at h
  exact h

end SarnakK.WeightedDescent.Harmonic
