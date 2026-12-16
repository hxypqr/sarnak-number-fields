module

public import SarnakK.DetectKShortVector

/-! # Quantitative common denominators for an initial segment of powers -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


variable {x : X.G}

def powerCost (s n : ℕ) := (2*s+2)^n

theorem power_pos (s n : ℕ) : 0 < powerCost s n := by unfold powerCost; positivity

theorem Control.powers (h : Control A B) (hx : ShortVector B (X.coord x)) (n : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B^powerCost s n ∧
      ∀ m ≤ n, ShortVector (B^powerCost s n) (X.coord (x^m)) ∧
        ∀ i, Denom q (X.coord (x^m) i) := by
  have hb := h.pos
  induction n with
  | zero =>
    refine ⟨1,one_pos,one_le_pow₀ hb,?_⟩
    intro m hm
    rw [show m = 0 by omega,pow_zero,A.law.zero]
    exact ⟨ShortVector.zero (by positivity),fun i => ⟨0,by simp⟩⟩
  | succ n ih =>
    obtain ⟨q,hq,hq',hw⟩ := ih
    obtain ⟨u,hu,hu',hv⟩ := hx.rational
    obtain ⟨D,hD,hL⟩ := h.laws
    let a := powerCost s n
    let N := B^a
    have hp : 0 < a := power_pos _ _
    have hB : B ≤ N := Nat.le_self_pow hp.ne' _
    have hN := hb.trans_le hB
    have he : B^powerCost s (n+1) = N^(2*s+2) := by
      unfold N a powerCost
      rw [pow_succ (2*s+2),pow_mul]
    have hN' : N ≤ B^powerCost s (n+1) := he.symm ▸ Nat.le_self_pow (by omega) _
    let Q := productCost D s q u
    have hQ : 0 < Q := productCost_pos hL.pos hq hu
    have hQ' : q*Q ≤ B^powerCost s (n+1) := by
      rw [he]
      unfold Q productCost cost
      calc
        _ ≤ N*(N*(N*N)^s) := Nat.mul_le_mul hq' (Nat.mul_le_mul (hD.trans hB)
          (Nat.pow_le_pow_left (Nat.mul_le_mul hq' (hu'.trans hB)) _))
        _ = N^(2*s+2) := by rw [pow_add,pow_mul,pow_two]; ring
    refine ⟨q*Q,Nat.mul_pos hq hQ,hQ',?_⟩
    intro m hm
    rcases Nat.lt_or_eq_of_le hm with hm|rfl
    · obtain ⟨hv',ht⟩ := hw m (by omega)
      exact ⟨hv'.mono hN',fun i => (ht i).enlarge (dvd_mul_right _ _)⟩
    obtain ⟨hv',ht⟩ := hw n le_rfl
    have hu₁ : Related X.coord 1 q (x^n) (x^n) := fun i => Cong.same (ht i).choose_spec
    have hu₂ : Related X.coord 1 u x x := fun i => Cong.same (hv i).choose_spec
    have hrat (i) : Denom (q*Q) (X.coord (x^n*x) i) :=
      (denom_of_cong (hL.product hu₁ hu₂ i)).enlarge (dvd_mul_left _ _)
    rw [pow_succ]
    refine ⟨⟨?_,q*Q,Nat.mul_pos hq hQ,hQ',hrat⟩,hrat⟩
    have hR : (1:ℝ) ≤ N := by exact_mod_cast hN
    refine (A.law.product le_rfl hR hv'.norm_le (hx.mono hB).norm_le).trans ?_
    rw [he,Nat.cast_pow N (2*s+2)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.law.trans hB)) (by positivity)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ hR (by omega))

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
