module

public import SarnakK.RowBridgeModels
public import SarnakK.LawEntropyReindex
public import SarnakK.PrimeEnvelope

/-!
# A single congruence controls row length, prime collisions and site mass
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open SarnakK.CellLaw
open scoped NumberField

variable {K V X B : Type} [Field K] [NumberField K] [Fintype B] [Fintype X]
    {v : V → 𝓞 K} {P : Ideal (𝓞 K)} {D : MarkedRow B X V}

structure CongruentRow (D : MarkedRow B X V) (v : V → 𝓞 K) (P : Ideal (𝓞 K)) : Prop where
  agree : ∀ z x y, D.mark z x ≠ 0 → D.mark z y ≠ 0 →
    Ideal.Quotient.mk P (v x) = Ideal.Quotient.mk P (v y)
  bound : ∀ z x, D.mark z x ≤ Ideal.absNorm P

variable [Fintype V]

theorem CongruentRow.size {J : Type} [Fintype J] {a : 𝓞 K} {u : J → 𝓞 K}
    (h : CongruentRow D v P) (hv : Function.Injective v) (C : RowCover P a v u) (z : X) :
    (D.support z).card ≤ Fintype.card J := by
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun x : ↥(D.support z) => C.index x.val) ?_
  intro x y he
  apply Subtype.ext
  apply C.embed hv
  exact Prod.ext (h.agree z x.val y.val (Finset.mem_filter.mp x.property).2
    (Finset.mem_filter.mp y.property).2) he

theorem CongruentRow.separated {I : Type} (p : I → Ideal (𝓞 K))
    (h : CongruentRow D v P) (hv : Function.Injective v)
    (z : X) (i : I) (hc : IsCoprime P (p i))
    (hd : ∀ x y, Ideal.absNorm (Ideal.span {v x - v y}) <
      Ideal.absNorm P * Ideal.absNorm (p i)) :
    Function.Injective (fun x : ↥(D.support z) => required p v i x.val) := by
  intro x y he
  apply Subtype.ext
  apply hv
  simp only [required,map_neg,neg_inj] at he
  exact ideal_pair_separation hc
    (h.agree z x.val y.val (Finset.mem_filter.mp x.property).2
      (Finset.mem_filter.mp y.property).2) he (hd _ _)

theorem CongruentRow.cap (h : CongruentRow D v P) {M : ℝ} (hb : ∀ b x, D.base b x ≤ M)
    {L b : ℝ} (hL : 0 ≤ L)
    (hs : M * Ideal.absNorm P / Fintype.card V * L ≤ b) (a : B) (z : X) (x : V) :
    D.weight a z x / Fintype.card V * L ≤ b := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hL) hs
  exact mul_le_mul (hb a x) (h.bound z x) (D.positive z x) ((D.nonneg a x).trans (hb a x))

end SarnakK.RecordFit
