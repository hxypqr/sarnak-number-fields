module

public import SarnakK.DetectKAugment

/-! # Eliminating an unrestricted drift from the bracket condition -/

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


variable {q b : ℤ}

theorem Bracket.change (h : Bracket L M A α β ζ x)
    (hx : Lift M γ x) (hq : q.natAbs ≤ H) (hb : H*M ≤ P)
    (k : I → ℤ) (b : ℤ) :
    Bracket L P A (q*α+form k γ-b) (q*β) (fun i => q*ζ i-k i) x := by
  intro i hi
  obtain ⟨n,hn⟩ := h i hi
  obtain ⟨z,hz⟩ := hx.integral k i
  have he : dot (fun i => q*ζ i-k i) (x i) = q*dot ζ (x i)-form k (x i) := by
    change _ = _ - ∑ j, (k j:ℝ)*x i j
    simp only [dot,sub_mul,mul_assoc,Finset.mul_sum,Finset.sum_sub_distrib]
  refine ⟨q*n+z-i*b,?_⟩
  rw [he,hz,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
  have hu : |(q:ℝ)| ≤ H := by
    have h' : |q| ≤ (H:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hq
    exact_mod_cast h'
  have hw : |(q:ℝ)*(β+i*α+dot ζ (x i)-n)| ≤ P/(L:ℝ) := by
    rw [abs_mul]
    refine (mul_le_mul hu hn (by positivity) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  convert hw using 2
  ring

def Simultaneous (L M : ℕ) (ζ : I → ℝ) :=
  ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ M ∧ ∀ i, Near (q*ζ i) (M/(L:ℝ))

theorem row_abs {q : ℤ} (h : q.natAbs ≤ H) : |(q:ℝ)| ≤ H := by
  have h' : |q| ≤ (H:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  exact_mod_cast h'

theorem Bracket.remove (hm : 11 ≤ M) (hi : Fintype.card I ≤ M) (hr : Fintype.card I ≤ r)
    (hM : M ≤ H) (hl : (H^3)^driftCost r ≤ L)
    (ha : A ⊆ Finset.range L) (hd : L ≤ M*A.card)
    (hx : Lift M γ x) (hz : ∀ i, |ζ i| ≤ M) (h : Bracket L M A α β ζ x)
    (hq : q ≠ 0) (hq' : q.natAbs ≤ H) (hk : Short.size H k)
    (hh : Near (q*α+form k γ) (H/(L:ℝ))) :
    Relation L ((H^3)^driftCost r) γ ∨ Simultaneous L ((H^3)^driftCost r) ζ := by
  obtain ⟨b,hb⟩ := hh
  have hp : 0 < H := by omega
  have h₁ : H ≤ H^3 := Nat.le_self_pow (by omega) _
  have h₂ : H^3 ≤ (H^3)^driftCost r := Nat.le_self_pow (by unfold driftCost; omega) _
  have h₃ : H*M + H ≤ H^3 := by
    rw [← Nat.mul_succ,pow_succ' H 2,sq]
    exact Nat.mul_le_mul_left _ ((by omega : M+1 ≤ H*2).trans (Nat.mul_le_mul_left _ (by omega)))
  have hu (i : I) : |(q:ℝ)*ζ i-k i| ≤ ↑(H^3:ℕ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (mul_le_mul (row_abs hq') (hz i) (by positivity) (by positivity))
      (row_abs (hk i))).trans (by exact_mod_cast h₃)
  have ht : (L:ℝ)*|q*α+form k γ-b| ≤ ↑(H^3:ℕ) := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < L by omega) : (0:ℝ) < L),mul_comm] at hb
    exact hb.trans (Nat.cast_le.mpr h₁)
  by_cases he : ∃ i, (↑(H^3:ℕ):ℝ)^driftCost r/L < |q*ζ i-k i|
  · have hm' := hM.trans h₁
    exact Or.inl ((h.change hx hq' (by omega : H*M ≤ H^3) k b).relation
      (hm.trans hm') (hi.trans hm') hr hl ha (hd.trans (Nat.mul_le_mul_right _ hm'))
      (hx.mono hm') hu ht he)
  refine Or.inr ⟨q,hq,hq'.trans (h₁.trans h₂),fun i => ⟨k i,?_⟩⟩
  rw [Nat.cast_pow (m := H^3)]
  exact le_of_not_gt fun h' => he ⟨i,h'⟩

end SarnakK.PrimeTransfer.MarkWave.OneParameter
