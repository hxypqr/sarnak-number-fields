module

public import SarnakK.SignBridgeOverlap

/-!
# Products of missing-vertex tests on a finite group
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

theorem Dual.product {F B : List G → G → ℂ} (h : Dual n F) (k : Dual n B) :
    Dual n (fun t x => F t x * B t x) := by
  simpa only [add_zero,starRingEnd_self_apply] using h.mix k.conjugate (0:G)

theorem Dual.trivial (n : ℕ) : Dual n (fun _ _ : _ => (1:ℂ)) (G := G) := by
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    exact ⟨fun _ _ => 1,fun _ _ => by simp,fun _ => ⟨_,ih,fun _ _ => by simp⟩⟩

theorem Dual.first (n : ℕ) {B : List G → G → ℂ} (h : ∀ t, UnitTest (B t)) :
    Dual (n+1) (fun t x => B t.tail (x+t.headD 0)) :=
  ⟨B,h,fun _ => ⟨_,Dual.trivial n,fun _ _ => (one_mul _).symm⟩⟩

theorem Dual.coefficient {F : List G → G → ℂ} (h : Dual (n+1) F) {c : ℂ}
    (hc : ‖c‖ ≤ 1) : Dual (n+1) (fun t x => c * F t x) :=
  (Dual.first n (B := fun _ _ => c) (fun _ _ => hc)).product h

variable [Fintype G]

abbrev draws (G : Type) [AddCommGroup G] [Fintype G] (s : ℕ) :=
  List.replicate s (uniform G)

theorem dual_power {D : List G → G → ℂ} (hD : Dual (n+1) D) (f : G → ℂ) :
    |against (draws G (n+1)) f D| ^ (2^(n+1) : ℕ) ≤ gowersPower n f := by
  have h := one_vertex (draws G (n+1)) f (D := D) (by simpa [draws] using hD)
  rw [draws,List.length_replicate,mixed_uniform] at h
  rw [pow_succ' (2:ℕ),pow_mul,sq_abs,← pow_mul,← pow_succ']
  exact h

end SarnakK.DifferenceLaw
