module

public import SarnakK.RowBridgeOperators
public import SarnakK.SeedBalance
public import SarnakK.IdealPair

/-!
# Common geometric constants for every entropy level
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)
open Frequency

/-- A generator is kept in a fixed compact family of directions,
expressed through its action on the real coordinate space. -/
def BalancedTime (e : Coordinates K) (B : ℝ) (a : 𝓞 K) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ^dK = (Ideal.absNorm (Ideal.span {a}) : ℝ) ∧
    ‖timeMul e a‖ ≤ B*ρ ∧ ∀ v, ρ*‖v‖ ≤ B*‖timeMul e a v‖

structure RowGeometry (e : Coordinates K) where
  B : ℝ
  C : ℝ
  D : ℝ
  one : 1 ≤ B
  large : 2 ≤ C
  bound : B ≤ C
  pos : 0 < D
  cost : D * (2*B)^dK ≤ C
  diameter : ∀ R : ℝ, 0 ≤ R → ∀ a : 𝓞 K, (∀ j, |(e a j : ℝ)| ≤ R) →
    (Ideal.absNorm (Ideal.span {a}) : ℝ) ≤ D * R ^ dK
  balance : ∀ a : 𝓞 K, a ≠ 0 → ∃ u : (𝓞 K)ˣ, BalancedTime e B ((u : 𝓞 K) * a)
  compare : ∀ {a b : 𝓞 K} {n : ℕ} {L : ℝ}, 0 < n → 0 < L → a ≠ 0 →
    (n:ℝ)⁻¹ • arch K a ∈ dyadicWindow K →
    dist ((n:ℝ)⁻¹ • arch K a) ((n:ℝ)⁻¹ • arch K b) ≤ 1/L →
    MultiplierControl e a b (1 + C/L)

theorem row_geometry (e : Coordinates K) : Nonempty (RowGeometry e) := by
  obtain ⟨b,hb,hu⟩ := seed_balancing e
  obtain ⟨c,hc,hc'⟩ := close_multiplier e
  obtain ⟨d,hd,hdiam⟩ := coordinate_norm_cap e
  let B := max 1 b
  let C := max c (max B (d*(2*B)^dK))
  have hB : b ≤ B := le_max_right _ _
  have hC : c ≤ C := le_max_left _ _
  refine ⟨⟨B,C,d,le_max_left _ _,hc.trans hC,(le_max_left _ _).trans (le_max_right _ _),
    hd,(le_max_right _ _).trans (le_max_right _ _),hdiam,?_,?_⟩⟩
  · intro a ha
    obtain ⟨u,ρ,hρ,he,hs,hi⟩ := hu a ha
    exact ⟨u,ρ,hρ,by rw [Ideal.span_singleton_mul_left_unit u.isUnit, he],hs.trans (mul_le_mul_of_nonneg_right hB hρ.le),
      fun v => (hi v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))⟩
  · intro a b n L hn hl ha hw h x
    refine (hc' hn hl ha hw h x).trans ?_
    gcongr

structure BalancedWindow (G : RowGeometry e) (A : EntropyWindow e R U) where
  a : 𝓞 K
  r : ℝ
  L : ℕ
  shape : WindowShape e A a r L
  balanced : BalancedTime e G.B a

variable {G : RowGeometry e} {A : EntropyWindow e R U}

def BalancedWindow.initial (G : RowGeometry e) {r : ℝ} {L : ℕ}
    (s : WindowShape e A 1 r L) : BalancedWindow G A where
  a := 1
  r := r
  L := L
  shape := s
  balanced := by
    refine ⟨1,one_pos,by rw [Ideal.span_singleton_one,Ideal.absNorm_top,Nat.cast_one,one_pow],?_,?_⟩
    · rw [mul_one]
      exact ((timeMul e 1).opNorm_le_bound zero_le_one
        (fun x => by rw [timeMul_one_apply,one_mul])).trans G.one
    · intro v
      rw [one_mul,timeMul_one_apply]
      exact le_mul_of_one_le_left (norm_nonneg _) G.one

theorem BalancedWindow.unit_lower (s : BalancedWindow G A) :
    1 ≤ (Ideal.absNorm (Ideal.span {s.a}) : ℝ) := by
  have ht : 0 < Ideal.absNorm (Ideal.span {s.a}) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp s.shape.nonzero))
  exact_mod_cast show 1 ≤ Ideal.absNorm (Ideal.span {s.a}) from ht

theorem BalancedWindow.inverse (s : BalancedWindow G A) (x : E) :
    ‖x‖ ≤ G.C * ‖timeMul e s.a x‖ := by
  obtain ⟨ρ,hρ,he,_,hb⟩ := s.balanced
  have h : 1 ≤ ρ :=
    (pow_le_pow_iff_left₀ zero_le_one hρ.le (show 0 < dK from Module.finrank_pos).ne').mp
      (by rw [one_pow,he]; exact s.unit_lower)
  exact (le_mul_of_one_le_left (norm_nonneg _) h).trans
    ((hb x).trans (mul_le_mul_of_nonneg_right G.bound (norm_nonneg _)))

end SarnakK.OrdinaryLaw
