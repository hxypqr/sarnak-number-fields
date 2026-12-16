module

public import SarnakK.DetectKDot

/-! # Producing a short row while absorbing a small linear drift -/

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


def Relation (L B : ℕ) (γ : I → ℝ) :=
  ∃ k : I → ℤ, k ≠ 0 ∧ Short.size B k ∧ Near (form k γ) (B/(L:ℝ))

theorem Relation.mono (h : Relation L B γ) (hb : B ≤ M) : Relation L M γ := by
  obtain ⟨k,hk,hk',hh⟩ := h
  exact ⟨k,hk,fun i => (hk' i).trans hb,hh.mono (by gcongr)⟩

def normalizeCost (r : ℕ) := 8 + 8*r

theorem normalize_size (hm : 11 ≤ M) (hr : H = (M^8)^r) :
    128*M^2+8*M*M*H + 8*M*(2*H) ≤ M^normalizeCost r := by
  rw [normalizeCost,pow_add,pow_mul M 8 r,← hr]
  have hh : 1 ≤ H := by rw [hr]; exact one_le_pow₀ (one_le_pow₀ (by omega))
  have h₁ : M^2 ≤ M^2*H := Nat.le_mul_of_pos_right _ hh
  have h₂ : M*H ≤ M^2*H := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  have h₃ : 152*M^2*H ≤ M^8*H := by
    rw [show 8 = 6+2 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((by norm_num : 152 ≤ 11^6).trans (Nat.pow_le_pow_left hm 6)))
  nlinarith

theorem absorb {q a : ℕ} {b : ℤ} (hm : 11 ≤ M) (hl : 0 < L)
    (ha : 0 < a) (ha' : a ≤ 8*M) (hq : q ≤ (M^8)^r)
    (hk : k ≠ 0) (hk' : Short.size (2*(M^8)^r) k) (hu : (L:ℝ)*|α| ≤ M)
    (hh : (L:ℝ)*|a*(form k γ + q*α)-b| ≤ 16*M*a) :
    Relation L (M^normalizeCost r) γ := by
  let V := (M^8)^r
  let c := fun i => (a:ℤ)*k i
  have hv := normalize_size (H := V) hm (r := r) rfl
  refine ⟨c,?_,?_,b,?_⟩
  · intro hc
    apply hk
    funext i
    have hh' : (a:ℤ)*k i = 0 := congrFun hc i
    exact (mul_eq_zero.mp hh').resolve_left (by positivity)
  · intro i
    rw [show c i = (a:ℤ)*k i from rfl,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul ha' (hk' i)).trans ((Nat.le_add_left _ _).trans hv)
  have he : form c γ = a*form k γ := by
    change (∑ i, (c i:ℝ)*γ i) = a*∑ i, (k i:ℝ)*γ i
    simp only [c,Int.cast_mul,Int.cast_natCast,Finset.mul_sum,mul_assoc]
  rw [he,le_div_iff₀ (by positivity),mul_comm,
    show (a:ℝ)*form k γ-b = (a*(form k γ + q*α)-b) - (a*q)*α by ring]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_add,abs_mul (a*q:ℝ),abs_of_nonneg (by positivity : (0:ℝ) ≤ a*q),
    mul_left_comm (L:ℝ) ((a:ℝ)*q)]
  have hw : 16*M*a + (a*q)*M ≤ M^normalizeCost r := by
    calc
      _ ≤ 16*M*(8*M) + (8*M*V)*M := Nat.add_le_add (Nat.mul_le_mul_left _ ha')
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha' hq))
      _ = 128*M^2+8*M*M*V := by ring
      _ ≤ _ := (Nat.le_add_right _ _).trans hv
  exact (add_le_add hh (mul_le_mul_of_nonneg_left hu (by positivity))).trans (by exact_mod_cast hw)

end SarnakK.PrimeTransfer.MarkWave.OneParameter
