module

public import SarnakK.PlaneKGram

/-! # Polynomial height bounds for short rectangular integer matrices -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan.Nil.Double
open Matrix ColourMatrix
open scoped Classical BigOperators Matrix
open SarnakK.Hecke.CoordinateInverse.Derivative.Periodic.Obstruction
  (realMat realMat_apply realMat_mul gram gram_ne cancelRows)

variable {ι κ τ : Type} {d D a b : ℕ}

def Bounded (D : ℕ) (M : Matrix ι κ ℤ) : Prop :=
  ∀ i j, (M i j).natAbs ≤ D

theorem Bounded.mono {A : Matrix ι κ ℤ} (h : Bounded a A) (hab : a ≤ b) :
    Bounded b A := fun i j => (h i j).trans hab

theorem Bounded.transpose {A : Matrix ι κ ℤ} (h : Bounded a A) :
    Bounded a Aᵀ := fun i j => h j i

theorem Bounded.smul {A : Matrix ι κ ℤ} (h : Bounded (D^a) A) {z : ℤ}
    (hz : z.natAbs ≤ D^b) : Bounded (D^(b+a)) (z • A) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul hz (h i j)

theorem Bounded.mul [Fintype κ] {A : Matrix ι κ ℤ} {B : Matrix κ τ ℤ}
    (h : Bounded (D^a) A) (h' : Bounded (D^b) B) (hd : Fintype.card κ ≤ D) :
    Bounded (D^(a+b+1)) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : κ, D^a*D^b := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (h i k) (h' k j)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,pow_succ',pow_add]
      exact Nat.mul_le_mul_right _ hd

variable [Fintype ι] [DecidableEq ι]

theorem Bounded.cofactors {G : Matrix ι ι ℤ} (h : Bounded (D^7) G)
    (hd : Fintype.card ι ≤ d) (hd' : d ≤ D) (hD : 1 ≤ D) :
    G.det.natAbs ≤ D^(8*d) ∧ Bounded (D^(8*d)) G.adjugate := by
  have h₀ : (1:ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hb (i j : ι) : |(G i j:ℝ)| ≤ (D:ℝ)^7 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast h i j
  have he : (Fintype.card ι).factorial * (D^7)^(Fintype.card ι) ≤ D^(8*d) := by
    have hn := hd.trans hd'
    refine (Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hn _))
      (le_refl ((D^7)^(Fintype.card ι)))).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right hD (by omega)
  have h₁ {z : ℤ} (hz : |(z:ℝ)| ≤ ((Fintype.card ι).factorial:ℝ)*(D^7:ℝ)^(Fintype.card ι)) :
      z.natAbs ≤ D^(8*d) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs] at hz
    apply le_trans _ he
    exact_mod_cast hz
  exact ⟨h₁ (det_bound G (one_le_pow₀ h₀) hb),
    fun i j => h₁ (adjugate_entry_bound G (one_le_pow₀ h₀) hb i j)⟩

end SarnakK.PrimeClasses.Kai.Vaughan.Nil.Double
