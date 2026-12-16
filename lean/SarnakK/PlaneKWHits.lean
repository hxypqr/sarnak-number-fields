module

public import SarnakK.PlaneKWeyl

/-!
# Amplifying a family of short rational approximations

At each positive multiple h of a frequency the denominator may differ.
Once the approximation at h = 1 is fixed, the integral error in comparing
the two approximations cannot jump, by induction in h.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl

def Hit (L s A : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ A ∧ ∃ n : ℤ, |(q:ℝ)*x-n| * (L:ℝ)^s ≤ A

variable {L H A B s : ℕ} {x : ℝ}

theorem Hit.raise (h : Hit L s A x) (hle : A ≤ B) : Hit L s B x := by
  obtain ⟨q,hq,hq',n,hn⟩ := h
  exact ⟨q,hq,hq'.trans hle,n,hn.trans (Nat.cast_le.mpr hle)⟩

theorem Hit.multiple {m : ℕ} (h : Hit L s A (m*x)) (hm : 0 < m) (hm' : m ≤ B) :
    Hit L s (A*B) x := by
  obtain ⟨q,hq,hq',n,hn⟩ := h
  refine ⟨q*m,by positivity,Nat.mul_le_mul hq' hm',n,?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact hn.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right A (hm.trans_le hm')))

theorem rational_continuation {δ Y M : ℝ} {p : ℕ} {n : ℤ}
    (hY : 0 < Y) (hp : 0 < p) (hp' : (p:ℝ) ≤ M)
    (hsize : M*(2*M^2)+M^2 < Y)
    (h : |(p:ℝ)*δ - n| * Y ≤ M^2) (hd : |δ| * Y ≤ 2*M^2) : |δ| * Y ≤ M^2 := by
  have hm := (Nat.cast_pos.mpr hp).trans_le hp'
  have h₀ : |(n:ℝ)| * Y < Y := by
    have h₁ : |(n:ℝ)| ≤ |(p:ℝ)*δ| + |(p:ℝ)*δ-n| := by
      simpa only [sub_sub_cancel] using abs_sub ((p:ℝ)*δ) ((p:ℝ)*δ-n)
    refine (mul_le_mul_of_nonneg_right h₁ hY.le).trans_lt ?_
    rw [add_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
    exact (add_le_add (mul_le_mul hp' hd (by positivity) hm.le) h).trans_lt hsize
  have hn : n = 0 := by
    have h' : |(n:ℝ)| < 1 := (mul_lt_mul_iff_left₀ hY).mp (by simpa using h₀)
    have h₁ : |n| < (1:ℤ) := by exact_mod_cast h'
    rw [abs_lt] at h₁
    omega
  rw [hn,Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc] at h
  exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp : 1 ≤ (p:ℝ))).trans h

theorem hits_amplify (hA : 1 ≤ A) (hL : 0 < L) (hh : 0 < H) (hB : 1 ≤ B)
    (hside : L ≤ H*B) (hsize : (A:ℝ)*(2*(A:ℝ)^2)+(A:ℝ)^2 < (L:ℝ)^s)
    (h : ∀ j : ℕ, 0 < j → j ≤ H → Hit L s A ((j:ℝ)*x)) :
    Hit L (s+1) (A^2*B) x := by
  have ha : 1 ≤ (A:ℝ) := by exact_mod_cast hA
  obtain ⟨q,hq,hq',n,hn⟩ := h 1 (by decide) hh
  rw [Nat.cast_one,one_mul] at hn
  let δ := (q:ℝ)*x-n
  have hδ : |δ| * (L:ℝ)^s ≤ (A:ℝ)^2 := hn.trans (by nlinarith)
  have hh' (j : ℕ) (hj : j ≤ H) : |(j:ℝ)*δ| * (L:ℝ)^s ≤ (A:ℝ)^2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨p,hp,hp',b,hb⟩ := h (j+1) (by omega) hj
      refine rational_continuation (n:=(q:ℤ)*b-(p:ℤ)*(j+1:ℕ)*n)
        (by positivity) hp (Nat.cast_le.mpr hp') hsize ?_ ?_
      · have he : (p:ℝ)*(((j+1:ℕ):ℝ)*δ) - (((q:ℤ)*b-(p:ℤ)*(j+1:ℕ)*n:ℤ):ℝ) =
            (q:ℝ) * ((p:ℝ)*(((j+1:ℕ):ℝ)*x)-b) := by
          unfold δ
          push_cast
          ring
        rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc,sq]
        exact mul_le_mul (Nat.cast_le.mpr hq') hb (by positivity) (by positivity)
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
      rw [add_mul,two_mul]
      exact add_le_add (ih (by omega)) hδ
  have hsq : A ≤ A^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  refine ⟨q,hq,hq'.trans (hsq.trans (Nat.le_mul_of_pos_right _ hB)),n,?_⟩
  have hfinal := hh' H le_rfl
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm (H:ℝ),mul_right_comm] at hfinal
  change |δ| * (L:ℝ)^(s+1) ≤ _
  rw [pow_succ,← mul_assoc,Nat.cast_mul,Nat.cast_pow]
  have h' : (L:ℝ) ≤ (H:ℝ)*B := by exact_mod_cast hside
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfinal (by positivity)

end SarnakK.PrimeTransfer.MarkGraph.Weyl
