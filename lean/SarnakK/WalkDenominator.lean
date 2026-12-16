module

public import SarnakK.RowSignBelow
public import SarnakK.RowSignClean
public import SarnakK.EdgeJoint

/-!
# Orbit denominators controlled by the density and the volume of the original graph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open Filter NumberField PrimeTransfer Hecke ColourMatrix OrbitOrders
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open ArchPeriod Overlap

def orbitLoss (d : ℕ) : ℕ := ∑ j : Fin d, loss (j.val+1)

theorem volume_cost {α Y M C t x D : ℝ} {m : ℕ}
    (ha : 0 < α) (hy : 0 < Y) (hM : 0 < M) (ht : 0 < t)
    (hpack : x ≤ C*Y) (hC : 8*M*C/α ≤ D) (hd : 0 ≤ D)
    (hl : 1 ≤ t*D^m) :
    8*M/(α*Y)/t * x ≤ D^(m+1) := by
  calc
    _ ≤ 8*M/(α*Y)/t * (C*Y) := mul_le_mul_of_nonneg_left hpack (by positivity)
    _ = 8*M*C/α * (1/t) := by field_simp
    _ ≤ D*D^m := mul_le_mul hC ((div_le_iff₀ ht).mpr (by rw [mul_comm]; exact hl))
      (by positivity) hd
    _ = _ := by ring

theorem orbit_cost {U x : ℝ} {D d m : ℕ} (hU : 0 ≤ U) (hx : 0 ≤ x)
    (hl : orbitLoss d ≤ D) (h : U*x ≤ (D:ℝ)^(m+1)) (j : Fin d) :
    (loss (j.val+1):ℝ)*(U*x)^2 ≤ ((D^(1+(m+1)*2):ℕ):ℝ) := by
  have hc : loss (j.val+1) ≤ orbitLoss d :=
    Finset.single_le_sum (f:=fun i : Fin d => loss (i.val+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [Nat.cast_pow,pow_add,pow_one,pow_mul]
  exact mul_le_mul (Nat.cast_le.mpr (hc.trans hl)) (pow_le_pow_left₀ (by positivity) h 2)
    (sq_nonneg _) (by positivity)

theorem marked_denominator {D i u b B J a H : ℕ} {X : ℝ}
    (A : BallSupply K) (hw : MarkedWindow a b B J i u H X)
    (hb : 1 < b) (hD : 2 ≤ D) {m : ℕ} (hm : D^(m+1) ≤ 2^i) :
    ∀ p ∈ A.T (2^u), D^m < rationalBelow p := by
  intro p hp
  have h₁ : (2:ℝ)^i ≤ Real.log X :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) (by decide : 2 ≠ 0)).trans hw.small_upper
  have h₂ : (2:ℕ)^i ≤ 2^u := by
    exact_mod_cast h₁.trans ((le_self_pow₀ ((one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))).trans h₁)
      (by omega : b ≠ 0)).trans hw.large_lower)
  have h₃ : D^m*2 ≤ 2^u := (Nat.mul_le_mul_left _ hD).trans (by
    rw [← pow_succ]; exact hm.trans h₂)
  have h₄ : ((D^m:ℕ):ℝ) ≤ ((2^u:ℕ):ℝ)/2 :=
    (le_div_iff₀ (by norm_num : 0 < (2:ℝ))).mpr (by exact_mod_cast h₃)
  exact_mod_cast h₄.trans_lt (primeBelow_large A hp)

omit [NumberField K] in
theorem spread_subset {I P : Finset (𝓞 K)} {G E : Arcs I P} {t D U : ℝ}
    (hs : QuotientSpread E t D U) (h : G ⊆ E) : QuotientSpread G t D U := by
  intro b hb hb' H ξ F hf
  exact hs b hb hb' H ξ F (hf.trans h)

end SarnakK.SimLift
