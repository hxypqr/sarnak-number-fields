module

public import SarnakK.PlaneKSandersSpan

/-!
# The Chang covering argument via bounded exponential growth
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

variable {S : Finset (AddChar G ℂ)} {ρ : ℝ} {R V : G → ℝ}

structure Stage (T : Finset G) (ρ : ℝ) (n : ℕ) (S : Finset (AddChar G ℂ))
    (R V : G → ℝ) : Prop where
  size : S.card ≤ n
  average : (𝔼 x, R x) = 1
  positive : ∀ x, exp (V x) ≤ R x
  growth : n/128 ≤ 𝔼 x : T, V x.val
  span : ∀ ψ, freq R ψ ≠ 0 → Controlled S ρ n ψ

theorem initial (T : Finset G) (ρ : ℝ) :
    Stage T ρ 0 ∅ (fun _ => 1) (fun _ => 0) := by
  refine ⟨by simp,by simp,by simp,by simp,fun ψ hψ => ?_⟩
  have he : ψ = 0 := by
    by_contra h
    exact hψ (by simp [freq,coefficient,Fintype.expect_eq_sum_div_card,
      AddChar.sum_eq_zero_iff_ne_zero.mpr h])
  intro x _
  simp [he]

theorem Stage.step [Nonempty T] (h : Stage T ρ n S R V) (hr : 0 ≤ ρ)
    (χ : AddChar G ℂ) (hχ : 1/2 ≤ ‖moment T χ‖) (hc : ¬ Controlled S ρ n χ) :
    Stage T ρ (n+1) (Insert.insert χ S) (update R T χ) (fun x => V x + reward T χ x) := by
  have hz : freq R χ = 0 := of_not_not fun hn => hc (h.span χ hn)
  refine ⟨(Finset.card_insert_le ..).trans (Nat.succ_le_succ h.size),
    (update_mean T hz).trans h.average,update_exp h.positive χ,?_,control_update T hr h.span χ⟩
  rw [Finset.expect_add_distrib,Nat.cast_succ,add_div]
  exact add_le_add h.growth (reward_mean hχ)

theorem Stage.bound [Nonempty T] (h : Stage T ρ n S R V)
    (hk : (Fintype.card G:ℝ) ≤ 2^k*T.card) : n ≤ 128*k := by
  have hT := mean_embed (fun x : T => x.val) Subtype.val_injective (r := (2:ℝ)^k)
    (by rwa [Fintype.card_coe]) R (fun x => (exp_pos _).le.trans (h.positive x))
  rw [h.average,mul_one] at hT
  have he := (exp_mean (fun x : T => V x.val)).trans
    ((Finset.expect_le_expect (fun x _ => h.positive x.val)).trans (hT.trans (binary_le_exp k)))
  have hh := h.growth.trans (exp_le_exp.mp he)
  exact_mod_cast (show (n:ℝ) ≤ 128 * k by linarith)

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
