module

public import SarnakK.PrefixBridgePrepared
public import SarnakK.PrefixBridgeDimensions
public import SarnakK.SeedRadius

/-!
# Choosing all prefix dimensions at once

The balanced generators, lower time radii and lower site radii
are fixed before the top scale. At each positive top radius the
upper word is read on a dyadic cube with the required volume.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField Seed CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def prefixLength (e : Coordinates K) : ℝ :=
  2 * ((prefix_balancing e).choose * prefixSeedRatio K)

def prefixFactor (e : Coordinates K) : ℝ :=
  2^dK * ((prefix_balancing e).choose * prefixSeedRatio K)

theorem prefixFactor_one (e : Coordinates K) : 1 ≤ prefixFactor e :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_mul_of_one_le_of_one_le (prefix_balancing e).choose_spec.1 (prefixSeedRatio_one K))

omit [NumberField K] in
theorem EntropySlots.prefix_span_one (S : EntropySlots K) (b : S.Tuple) : 1 ≤ S.spanSize b := by
  refine Finset.one_le_prod₀ fun s _ => ?_
  let i := Classical.arbitrary (S.I s (b s))
  have h : (2:ℝ) ≤ Fintype.card (𝓞 K ⧸ S.p s (b s) i) := by
    exact_mod_cast (show 2 ≤ Fintype.card (𝓞 K ⧸ S.p s (b s) i) from Fintype.one_lt_card)
  linarith only [h,S.upper s (b s) i]

variable {B : Type} [Fintype B] {r : B → Ideal (𝓞 K)}

structure PrefixDesign (e : Coordinates K) (S : EntropySlots K)
    (F : PrefixFrame S.ideals r) (T A : ℝ) where
  k : S.Tuple → ℕ
  q : S.Tuple → ℕ
  side : S.Tuple → ℕ → ℕ
  scale : ∀ j, F.scale j = 3/4*T^dK*S.spanSize j
  shape : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤
    prefixSeedRatio K * F.scale (prefixTuple u)
  fits : ∀ j, F.scale j ≤ A*S.spanSize j
  large : ∀ j, 1 ≤ A*S.spanSize j
  pos : ∀ j, 0 < k j
  bound : ∀ u, 3 * ‖timeMul e (F.d u)‖ ≤ k (prefixTuple u)
  time : ∀ j, (k j : ℝ)^dK ∈ Set.Icc (F.scale j) (prefixFactor e * F.scale j)
  lower : ∀ j, (q j : ℝ)^dK ∈ Set.Icc (A*S.spanSize j) (2^dK * (A*S.spanSize j))
  length : ∀ j (N : ℕ), 0 < N → (k j : ℝ)*N ≤ prefixLength e*((2^(side j N) : ℕ) : ℝ)
  upper : ∀ j (N : ℕ), 0 < N → ((2^(side j N) : ℕ) : ℝ)^dK ∈
    Set.Icc ((N : ℝ)^dK * (A*S.spanSize j)) (2^dK * ((N : ℝ)^dK * (A*S.spanSize j)))

variable {a : 𝓞 K} {n : ℕ} {α γ : ℝ} {P : Prepared a n α γ}
    (C : CutData P.D) (η : ProductIndex K → (𝓞 K)ˣ) {S : EntropySlots K}
    (G : PrefixSeeds P S)

set_option maxHeartbeats 1800000 in
theorem PrefixSeeds.design (e : Coordinates K) {A : ℝ} (hA : prefixSeedScale K P.D.m ≤ A) :
    ∃ θ, Nonempty (PrefixDesign e S ((G.frame C η).rotate θ) (radius P.D.m) A) := by
  let F := G.frame C η
  let X := fun j => A * S.spanSize j
  have hs (j) : 1 ≤ F.scale j :=
    one_le_mul_of_one_le_of_one_le (prefixSeedScale_one K P.valid) (S.prefix_span_one j)
  have hx (j) : F.scale j ≤ X j :=
    mul_le_mul_of_nonneg_right hA (S.spanSize_pos j).le
  obtain ⟨θ,k,hk,hb,hl,hu,hn⟩ := F.dimensions e
    (prefix_balancing e).choose_spec.1 (prefixSeedRatio_one K)
    (prefix_balancing e).choose_spec.2 (G.shape C η) X hs hx
  choose q hq hq' using fun j =>
    prefix_dyadic_volume (show 0 < dK from Module.finrank_pos) ((hs j).trans (hx j))
  choose n' hn' using fun N => hn (N+1) (Nat.succ_pos N)
  refine ⟨θ,⟨⟨k,fun j => 2^(q j),fun j N => n' (N-1) j,?_,?_,hx,
    fun j => (hs j).trans (hx j),hk,hb,fun j => ⟨hl j,hu j⟩,fun j => ⟨hq j,hq' j⟩,?_,?_⟩⟩⟩
  · intro j
    rw [radius_real_pow]
    rfl
  · intro u
    rw [PrefixFrame.rotated_ideal]
    exact G.shape C η u
  · rintro j (_|N) hN
    · omega
    · exact (hn' N j).1
  · rintro j (_|N) hN
    · omega
    · exact (hn' N j).2

end SarnakK.OrdinaryLaw
