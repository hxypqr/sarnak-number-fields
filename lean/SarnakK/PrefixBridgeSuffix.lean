module

public import SarnakK.PrefixBridgeAtom
public import SarnakK.RowBridgeBounds

/-!
# Top-prime data from a separated suffix

Two distinct slots already yield the norm gap needed to separate
the top from the old periods. The same growth makes all top radii
exceed any fixed threshold. The other slots are retained for the
row and storage estimates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Filter CellLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

structure PrefixSuffix (S : EntropySlots K) (J : ℕ) (M : ℝ) where
  pair : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j))
  prime : ∀ i, (S.ideals i).IsPrime
  generated : ∀ t, ∃ z : 𝓞 K, Ideal.span {z} = S.ideals t
  count : 5 ≤ Fintype.card S.S
  cut : ∀ i, (J : ℝ)^3 < Ideal.absNorm (S.ideals i)
  small : ∑ s, (S.v s)⁻¹ ≤ 1/12
  width : ∀ b : S.Tuple, ∀ d : ∀ s, S.I s (b s),
    (∏ s, (Ideal.absNorm (S.p s (b s) (d s)) : ℝ)) ≤ 3/2 * S.spanSize b
  penalty : ∀ b, S.penalty b ≤ M
  last : S.S
  dominant : ∀ b, S.spanSize b ≤ (S.x last (b last))^2

variable {S : EntropySlots K} {J : ℕ} {M : ℝ} (D : PrefixSuffix S J M)

include D in
theorem PrefixSuffix.gap (hJ : 2 ≤ (J : ℝ)) (b : S.Tuple) :
    (J : ℝ) ≤ S.spanSize b ∧ 4*(J : ℝ)^3 ≤ 3/2 * S.spanSize b := by
  let d := fun s => Classical.arbitrary (S.I s (b s))
  have h₁ : 4 ≤ (J : ℝ)^3 :=
    (by norm_num : (4:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hJ _)
  have h₂ : 2 ≤ Fintype.card S.S := (by decide : 2 ≤ 5).trans D.count
  have hg : 4*(J : ℝ)^3 ≤ 3/2 * S.spanSize b := by
    calc
      _ ≤ ((J : ℝ)^3)^2 := by rw [sq]; gcongr
      _ ≤ ((J : ℝ)^3)^Fintype.card S.S :=
        pow_le_pow_right₀ (by linarith only [h₁]) h₂
      _ = ∏ _s : S.S, (J : ℝ)^3 := by rw [Finset.prod_const,Finset.card_univ]
      _ ≤ ∏ s, (Ideal.absNorm (S.p s (b s) (d s)) : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity)
          fun s _ => (D.cut ⟨s,⟨b s,d s⟩⟩).le
      _ ≤ _ := D.width b d
  have hh : (J : ℝ) ≤ (J : ℝ)^3 := le_self_pow₀ (by linarith only [hJ]) (by decide)
  exact ⟨by linarith only [hg,hh,h₁],hg⟩

structure PrefixTop (A : RowAnalysis e) (P : BallSupply K) (S : EntropySlots K)
    (J N₀ : ℕ) (M d : ℝ) where
  nonempty : ∀ b, Nonempty ↥(P.T (S.prefixN b))
  large : ∀ b, N₀ ≤ S.prefixN b
  row : ∀ b, RowBounds A P (S.prefixN b) M
  round : ∀ b, (S.prefixN b : ℝ)^dK ≤ S.spanSize b ∧
    S.spanSize b ≤ 4/3 * (S.prefixN b : ℝ)^dK
  gap : ∀ b, (J : ℝ)^3 ≤ (S.prefixN b : ℝ)^dK/2
  cost : ∀ i : ↥(prefixBands P S.prefixN nonempty).pool,
    bandAtom S.prob (prefixBands P S.prefixN nonempty).label i * Ideal.absNorm i.val ≤ d

set_option maxHeartbeats 1800000 in
theorem RowAnalysis.prefix_top (A : RowAnalysis e) (P : BallSupply K) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ N₀ : ℕ, ∃ H : ℝ, 2 ≤ H ∧
      ∀ (S : EntropySlots K) (J : ℕ) (M : ℝ) (D : PrefixSuffix S J M), H ≤ J →
        (∀ b, κ * (1 + Real.log (S.spanSize b)) ≤ M) →
        Nonempty (PrefixTop A P S J N₀ M (κ / S.v D.last)) := by
  obtain ⟨k,hk,hs⟩ := A.sufficient P
  obtain ⟨m,hm⟩ := eventually_atTop.mp hs
  obtain ⟨c,_,ht⟩ := A.prefix_atom P
  refine ⟨max k c,hk.trans (le_max_left _ _),fun N₀ => ?_⟩
  obtain ⟨a,_,ha⟩ := ht (max N₀ m)
  refine ⟨max 2 a,le_max_left _ _,fun S J M D hJ hM => ?_⟩
  have h₁ := (le_max_left _ _).trans hJ
  have h₂ := (le_max_right _ _).trans hJ
  obtain ⟨hne,hpos,hl,hr,hcost⟩ := ha S D.last D.prime D.pair
    (fun b => h₂.trans (D.gap h₁ b).1) D.dominant
  refine ⟨⟨hne,fun b => (le_max_left _ _).trans (hl b),?_,hr,?_,?_⟩⟩
  · intro b
    refine hm _ ((le_max_right _ _).trans (hl b)) M (le_trans ?_ (hM b))
    have hn : (1:ℝ) ≤ S.prefixN b := by exact_mod_cast hpos b
    have hx := Real.log_le_log (zero_lt_one.trans_le hn)
      ((le_self_pow₀ hn (show dK ≠ 0 from Module.finrank_pos.ne')).trans (hr b).1)
    exact mul_le_mul (le_max_left _ _) (add_le_add_right hx _)
      (add_nonneg zero_le_one (Real.log_nonneg hn)) (zero_le_one.trans (hk.trans (le_max_left _ _)))
  · intro b
    linarith only [(D.gap h₁ b).2,(hr b).2]
  · exact fun i => (hcost i).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (S.mass_pos D.last).le)

end SarnakK.OrdinaryLaw
