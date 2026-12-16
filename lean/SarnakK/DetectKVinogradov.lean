module

public import SarnakK.DetectKGap

/-! # Quantitative recovery of a phase from many good multiples -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators


variable {T L d : ℕ} {A : Finset ℕ} {θ ε : ℝ}

theorem gap_near (hd : 0 < d) (hT : 8*d ≤ T) (ht : T ≤ L)
    (hs : A ⊆ Finset.range L) (hA : L ≤ d * A.card)
    (hit : ∀ i ∈ A, Near ((i:ℝ)*θ) ε) :
    ∃ g : ℕ, 0 < g ∧ g ≤ T ∧ T ≤ 8*d*g ∧ Near ((g:ℝ)*θ) (2*ε) := by
  obtain ⟨i,hi,j,hj,hij,hg,hg'⟩ := gap hd hT ht hs hA
  refine ⟨j-i,Nat.sub_pos_of_lt hij,hg,hg',?_⟩
  rw [Nat.cast_sub hij.le,sub_mul,two_mul]
  exact (hit j hj).sub (hit i hi)

private theorem remove_integer {x E : ℝ} (h : Near x E) (hx : |x| + E < 1) :
    |x| ≤ E := by
  obtain ⟨n,hn⟩ := h
  have hn' : |(n:ℝ)| < 1 := by
    rw [show (n:ℝ) = x - (x-n) by ring]
    exact (abs_sub _ _).trans_lt ((add_le_add_right hn _).trans_lt hx)
  have h₀ : |n| < 1 := by exact_mod_cast hn'
  have : n = 0 := by rcases abs_lt.mp h₀ with ⟨_,_⟩; omega
  simpa [this] using hn

private theorem small {a : ℕ} (hd : 0 < d) (ha : a ≤ 8*d)
    (he : 0 ≤ ε) (hσ : 512*(d:ℝ)^2*ε ≤ 1) :
    16*(d:ℝ)*a*ε+2*ε+a*(2*ε) < 1 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ha' : (a:ℝ) ≤ 8*d := by exact_mod_cast ha
  have hc : 16*(d:ℝ)*a+2+2*a ≤ 256*(d:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  linarith [mul_le_mul_of_nonneg_right hc he]

set_option maxHeartbeats 700000 in
theorem vinogradov (hd : 0 < d) (hL : 8*d ≤ L)
    (hs : A ⊆ Finset.range L) (hA : L ≤ d * A.card)
    (he : 0 ≤ ε) (hσ : 512*(d:ℝ)^2*ε ≤ 1)
    (hit : ∀ i ∈ A, Near ((i:ℝ)*θ) ε) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 8*d ∧ ∃ b : ℤ, (L:ℝ)*|a*θ-b| ≤ 16*d*a*ε := by
  obtain ⟨a,ha,ha',_,b,hb⟩ := gap_near hd le_rfl hL hs hA hit
  let y := (a:ℝ)*θ-b
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have aux (T : ℕ) (ht : T ≤ L) : (T:ℝ)*|y| ≤ 16*d*a*ε := by
    induction T with
    | zero => rw [Nat.cast_zero,zero_mul]; positivity
    | succ T ih =>
      by_cases hT : T+1 ≤ 8*d
      · have hT' : ((T+1:ℕ):ℝ) ≤ 8*d := by exact_mod_cast hT
        calc
          ((T+1:ℕ):ℝ)*|y| ≤ 8*(d:ℝ)*(2*ε) := mul_le_mul hT' hb (abs_nonneg _) (by positivity)
          _ = 16*(d:ℝ)*1*ε := by ring
          _ ≤ 16*(d:ℝ)*a*ε := by gcongr
      obtain ⟨g,_,hg,hg',n,hn⟩ := gap_near hd (le_of_not_ge hT) ht hs hA hit
      have hs' : Near ((g:ℝ)*y) (a*(2*ε)) := by
        refine ⟨a*n-g*b,?_⟩
        push_cast
        unfold y
        rw [show (g:ℝ)*(a*θ-b)-(a*n-g*b) = a*(g*θ-n) by ring,abs_mul,Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left hn (by positivity)
      have hgy : |(g:ℝ)*y| ≤ 16*d*a*ε+2*ε := by
        rw [abs_mul,Nat.abs_cast]
        calc
          (g:ℝ)*|y| ≤ ((T+1:ℕ):ℝ)*|y| := by gcongr
          _ = (T:ℝ)*|y|+|y| := by push_cast; ring
          _ ≤ _ := add_le_add (ih (by omega)) hb
      have hgy' := remove_integer hs' ((add_le_add_left hgy _).trans_lt (small hd ha' he hσ))
      rw [abs_mul,Nat.abs_cast] at hgy'
      calc
        ((T+1:ℕ):ℝ)*|y| ≤ 8*(d:ℝ)*g*|y| := by gcongr; exact_mod_cast hg'
        _ = 8*(d:ℝ)*(g*|y|) := mul_assoc _ _ _
        _ ≤ 8*(d:ℝ)*(a*(2*ε)) := by gcongr
        _ = _ := by ring
  exact ⟨a,ha,ha',b,aux L le_rfl⟩

end SarnakK.PrimeTransfer.MarkWave.Weyl
