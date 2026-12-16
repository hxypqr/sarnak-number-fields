module

public import SarnakK.MarkWaveScale
public import SarnakK.MarkWaveDensity

/-!
# Normalized discrepancy for a fixed bounded test

The estimates for the diagonal, the mixed terms and the size of
the outer box leave two inverse powers of the dyadic index even
in dimension one.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke OrdinaryLaw Filter
open scoped Classical

theorem normalize {P t L A N M V c x z : ℝ} {d : ℕ} (hd : 0 < d)
    (hp : 0 < P) (ht : 1 ≤ t) (hl : 1 ≤ L) (ha : 0 ≤ A)
    (hn : 0 ≤ N) (hm : 0 ≤ M) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hM : M ≤ L * P^d) (hV : V ≤ A * (N*P/t^6)^d) (hZ : P^d * z ≤ 1)
    (h : x^2 ≤ 4 * (N^d * c^2) * (V * (M * (1 + M*z)))) :
    t/P^d * x ≤ Real.sqrt (4*A*L*(1+L)) * c * N^d / t^2 := by
  have ht' := zero_lt_one.trans_le ht
  have hl' := zero_lt_one.trans_le hl
  have hs : M*z ≤ L := by
    refine (mul_le_mul_of_nonneg_right hM hz).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hl'.le hZ
  have hb : x^2 ≤ 4 * (N^d*c^2) * (A * (N*P/t^6)^d * (L * P^d * (1+L))) :=
    h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hV (mul_le_mul hM (add_le_add le_rfl hs) (by positivity) (by positivity))
        (by positivity) (by positivity)) (by positivity))
  have htt : t^6 ≤ (t^6)^d := le_self_pow₀ (one_le_pow₀ ht) hd.ne'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  conv_rhs => rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  rw [div_pow t,div_pow (N*P),mul_pow N P]
  calc
    _ = 4*A*L*(1+L)*c^2*(N^d)^2*t^2/(t^6)^d := by
      field_simp
    _ ≤ 4*A*L*(1+L)*c^2*(N^d)^2*t^2/t^6 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) htt
    _ = _ := by field_simp

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 1000000 in
theorem fixed_test (e : Coordinates K) (A : BallSupply K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i : ℕ in atTop,
      ∀ {ξ c : ℝ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)], A.Cell i ξ c P →
      ∀ {N : ℕ}, 2^i*(i+1)^7 ≤ N → ∀ {f : ↥(cube e N) → ℝ},
      (∑ x, f x = 0) → ∀ {b : ℝ}, 0 ≤ b → (∀ x, |f x| ≤ b) →
      ratio K i * discrepancy (cube e N) (directions P) f ≤
        C * b * Fintype.card ↥(cube e N) / ((i:ℝ)+1)^2 := by
  obtain ⟨C,θ,hC,hθ,hθ',hmix⟩ := prime_mix e
  obtain ⟨m,hm⟩ := steps_for_scale dK hθ hθ'
  obtain ⟨L,hL,hl⟩ := prime_count e A
  let D := (2*(1+(m:ℝ)*C)+1)^dK
  refine ⟨Real.sqrt (4*D*L*(1+L)),Real.sqrt_nonneg _,?_⟩
  filter_upwards [dyadic_dominates 6] with i hi
  intro ξ c P _ H N hN f hf b hb hu
  have ha := (hmix H).sieve (m*i) (outer e N _) (outer_cover e N (by positivity)) hf hu
  have hv := cost_box e m hC hi hN
  rw [show (outer e N (C*((2^i:ℕ):ℝ)^2) 0).card = N^dK from card_cube e N,Nat.cast_pow N] at ha
  rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  refine normalize Module.finrank_pos (by positivity) (le_add_of_nonneg_left (by positivity))
    hL (by unfold D; positivity) (Nat.cast_nonneg N) (Nat.cast_nonneg _)
    hb (pow_nonneg hθ _) (hl H) hv (hm i) ?_
  exact ha

end SarnakK.PrimeTransfer.MarkWave
