module

public import SarnakK.DetectKDirichlet

/-! # Linear recurrence with a constant term and a small drift -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B H L M P T : ℕ} {k : I → ℤ}
    {A : Finset ℕ} {ζ γ : I → ℝ} {x : ℕ → I → ℝ} {α β ε : ℝ}


theorem linear_recurrence (hm : 0 < M) (hl : 8*M ≤ L)
    (ha : A ⊆ Finset.range L) (hd : L ≤ M*A.card)
    (he : 0 ≤ ε) (hs : 512*(M:ℝ)^2*(ε+ε) ≤ 1)
    (hit : ∀ h ∈ A, Near (β+h*α) ε) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 8*M ∧ ∃ b : ℤ, (L:ℝ)*|a*α-b| ≤ 16*M*a*(ε+ε) := by
  have hA : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (by omega : 0 < M*A.card))
  let m := A.min' hA
  let S := A.image fun h => h-m
  have h₁ : S ⊆ Finset.range L := by
    intro h hh
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hh
    exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (Finset.mem_range.mp (ha hk)))
  have h₂ (a) (ha : a ∈ A) : m ≤ a := Finset.min'_le _ _ ha
  have h₃ : S.card = A.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    have := h₂ i hi
    have := h₂ j hj
    dsimp only at hij
    omega
  refine Weyl.vinogradov hm hl h₁ (by rwa [h₃]) (by positivity) hs ?_
  intro h hh
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hh
  have h := (hit k hk).sub (hit m (Finset.min'_mem _ hA))
  rw [Nat.cast_sub (h₂ k hk)]
  convert h using 1
  ring

def Lift (B : ℕ) (γ : I → ℝ) (x : ℕ → I → ℝ) :=
  ∀ h i, |x h i| ≤ B ∧ ∃ z : ℤ, x h i = h*γ i-z

omit [Fintype I] in
theorem Lift.mono (hx : Lift B γ x) (hb : B ≤ M) : Lift M γ x :=
  fun h i => ⟨(hx h i).1.trans (Nat.cast_le.mpr hb),(hx h i).2⟩

theorem Lift.integral (hx : Lift B γ x) (k : I → ℤ) (h : ℕ) :
    ∃ z : ℤ, form k (x h) = h*form k γ-z := by
  choose n hn using fun i => (hx h i).2
  refine ⟨∑ i, k i*n i,?_⟩
  change (∑ i, (k i:ℝ)*x h i) = h*(∑ i, (k i:ℝ)*γ i)-_
  simp only [hn,Int.cast_sum,Int.cast_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end SarnakK.PrimeTransfer.MarkWave.OneParameter
