module

public import SarnakK.PrefixBridgeTarget
public import SarnakK.SeedStart
public import SarnakK.LawEntropyPowers

/-!
# Fitting the nominal prefix volume into the arithmetic grid

The first scale leaves room for the seed period and the largest
unshrunk nominal volume. The single height at the cut works for
every history state of the initial interval.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField Hecke CellLaw PrimeTransfer Seed EntropyScale EntropyGrid
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
    {L : UpperBox e Ω R U P}
    {C L₁ : ℕ} {A : Source P} {G : Mesh K C L₁} {n : ℕ}
    {C₀ r₀ c t : ℝ} {N₀ : ℕ} {ε κ δ : ℝ}
local notation "dK" => Module.finrank ℚ K

theorem prefix_mesh {d : ℕ} (hd : 1 ≤ d) {u c : ℝ} (hc : 2 ≤ c)
    (hm : meshSize d c u ≤ L₁) : 10 * slotCount u ≤ L₁ := by
  refine le_trans ?_ hm
  unfold meshSize
  apply le_trans _ (Nat.le_add_right _ _)
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : 10 ≤ c * (1 + 4*(d:ℝ)) := by
    nlinarith only [hc,h₁,mul_le_mul hc
      (by linarith : (5:ℝ) ≤ 1 + 4*(d:ℝ)) (by norm_num) (by linarith)]
  exact Nat.cast_le (α := ℝ) |>.mp (by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans (Nat.le_ceil _))

variable (Z : PrefixTarget L C₀ r₀ c t N₀ ε κ δ n) (s : Start e R U n r₀ δ) (B : Chain A G n)

include Z in
set_option maxHeartbeats 1100000 in
theorem PrefixTarget.grid (hB : B.first = initial n) :
    let j := early n
    let J := B.height j
    let T := (Seed.radius s.P.D.m : ℝ)
    (normCap K s.P.D.m : ℝ) ≤ scale K (B.first / 8) ∧
    (normCap K s.P.D.m : ℝ) ≤ J ∧
    PrefixSizing e L.B C₀ T r₀ (T^2) (prefixFactor e) ∧
    prefixSeedScale K s.P.D.m ≤ prefixDensity e C₀ s.P.D.m ∧
    (∀ S : EntropySlots K, S = B.block 0 (j*EntropyScale.width n) →
      ∀ b, (T^2)^dK * S.spanSize b ≤ J) ∧
    (Seed.radius (2^n) : ℝ) ≤ J := by
  intro j J T
  have h : (T^2)^dK ≤ scale K (B.first/8) := by
    unfold T
    rw [hB,initial,← s.P.order,← pow_mul,Nat.mul_comm 2,pow_mul,radius_real_pow,
      normScale,← Nat.cast_pow,← pow_mul]
    apply (scale_strict K).monotone
    omega
  have hx : scale K (B.first/8) ≤ (J : ℝ) :=
    ((scale_strict K).monotone (by omega : B.first / 8 ≤ B.first / 4)).trans
      (B.height_lower j)
  have hv : (normCap K s.P.D.m : ℝ) ≤ (T^2)^dK := by unfold T; rw [s.P.order]; exact Z.volume
  have ht : 1 ≤ T := by unfold T; exact_mod_cast (show 1 ≤ Seed.radius s.P.D.m from Seed.radius_pos _)
  refine ⟨hv.trans h,(hv.trans h).trans hx,⟨zero_lt_one.trans_le Z.balance,
    zero_lt_one.trans_le ht,?_,prefixFactor_one e,Z.radius⟩,?_,?_,?_⟩
  · unfold T
    rw [s.P.order]
    exact Z.width
  · rw [s.P.order]
    exact Z.density
  · rintro _ rfl
    exact B.height_upper h j
  · rw [← s.P.order]
    have h₂ : T ≤ T^2 := le_self_pow₀ ht (by decide)
    exact h₂.trans ((le_self_pow₀ (ht.trans h₂)
      (show dK ≠ 0 from Module.finrank_pos.ne')).trans (h.trans hx))

end SarnakK.OrdinaryLaw
