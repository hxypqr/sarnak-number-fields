module

public import SarnakK.HeckeBridgeGridInterpolation
public import SarnakK.HeckeBridgeOnRays
public import SarnakK.HeckeBridgeRational

/-!
# Positive grids, inverse dilations and congruences on the integer ring
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open Malcev
variable {K : Type} [Field K] [NumberField K] {f : 𝓞 K → ℝ} {e : Coordinates K}

def Denom (D : ℕ) (x : ℝ) := ∃ a : ℤ, (D:ℝ)*x = a

theorem denom_of_cong (h : Cong m D x y) : Denom D x := by
  obtain ⟨a,b,ha,_⟩ := h
  exact ⟨a,ha⟩

theorem Denom.enlarge {r : ℕ} (h : Denom D x) (hd : D ∣ r) : Denom r x := by
  obtain ⟨a,ha⟩ := h
  exact denom_of_cong ((Cong.same (m := 0) ha).enlarge hd)

omit [NumberField K] in
theorem inverse_values (hf : OnRays d f) (hq : 0 < q) (b : 𝓞 K)
    (h : ∀ t, Denom D (f (b + (q:𝓞 K)*t))) (x : 𝓞 K) :
    Denom (gridCost D q d) (f x) := by
  obtain ⟨P,hp,he⟩ := hf b (x-b)
  have hv (i : ℕ) (_ : i ≤ d) : Denom D (P.eval (node q i)) := by
    rw [node,← he,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
    exact h _
  have hg := grid_cong hp hq hv (Cong.one (m := 0))
  have hr := he 1
  rw [one_smul,add_sub_cancel,Nat.cast_one] at hr
  rw [hr]
  exact denom_of_cong hg

def Positive (e : Coordinates K) (x : 𝓞 K) := ∀ j, 0 < e x j

theorem positive_values (hf : OnRays d f) (h : ∀ t, Positive e t → Denom D (f t))
    (x : 𝓞 K) : Denom (gridCost D 1 d) (f x) := by
  let v := e.symm (fun j => |e x j|+1)
  obtain ⟨P,hp,he⟩ := hf x v
  have hv (i : ℕ) (_ : i ≤ d) : Denom D (P.eval (node 1 i)) := by
    rw [node,one_mul,← he]
    apply h
    intro j
    rw [map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,
      show e v = (fun j => |e x j|+1) from e.apply_symm_apply _,nsmul_eq_mul]
    push_cast
    have hi : 0 ≤ (i:ℤ) * (|e x j| + 1) := by positivity
    linarith [neg_le_abs (e x j)]
  have hg := grid_cong hp Nat.one_pos hv (Cong.zero (m := 0) (q := 1))
  have hr := he 0
  rw [zero_smul,add_zero,Nat.cast_zero] at hr
  rw [hr]
  exact denom_of_cong hg

theorem ray_cong (hf : OnRays d f) (h : ∀ t, Denom D (f t))
    {a b : 𝓞 K} (hab : reduceMod K m a = reduceMod K m b) :
    Cong m (gridCost D 1 d) (f a) (f b) := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hab)
  obtain ⟨P,hp,he⟩ := hf b z
  have hv (i : ℕ) (_ : i ≤ d) : Denom D (P.eval (node 1 i)) := by
    rw [node,← he]
    exact h _
  have hu : Cong m 1 (m:ℝ) 0 := ⟨m,0,by simp,by simp,by simp⟩
  have h₁ := he m
  rw [nsmul_eq_mul,← hz,add_sub_cancel] at h₁
  have h₂ := he 0
  rw [zero_smul,add_zero,Nat.cast_zero] at h₂
  rw [h₁,h₂]
  exact grid_cong hp Nat.one_pos hv hu

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
