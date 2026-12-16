module

public import SarnakK.PrefixBridgeSeed
public import SarnakK.LawEntropyBatch

/-!
# Prefix paths with nominal cell weights

The lower scale uses a common lower bound for the seed norm.
All prefix probabilities are the nominal cell weights. The resulting
variance is controlled by the sum of the inverse mass quotas.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
    {B : Type} [Fintype B] {m : B → Ideal (𝓞 K)}
    (S : EntropySlots K)

set_option maxHeartbeats 1200000 in
theorem EntropySlots.prefix_variance (F : PrefixFrame S.ideals m)
    (hlaw : ∀ s j, F.p s j = slotWeights (S.I s) (S.x s) j)
    (h : ∑ s, (S.v s)⁻¹ ≤ 1/12) :
    F.variance ≤ 12 * ∑ s, (S.v s)⁻¹ := by
  have he : (∑ s, (2 / S.v s + 4 * (S.v s)⁻¹)) = 6 * ∑ s, (S.v s)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine (F.variance_le (fun s => 2/S.v s) (fun s => (S.v s)⁻¹)
    (fun s => div_nonneg (by norm_num) (S.mass_pos s).le)
    (fun s => inv_nonneg.mpr (S.mass_pos s).le) ?_ ?_ (by rw [he]; linarith)).trans
    (by rw [he]; linarith)
  · intro s j i
    change F.p s j * Ideal.absNorm (S.p s j i) ≤ _
    rw [hlaw,← ideal_quotient_card]
    exact (weight_bounds (S.I s) (S.x s) (Z := fun j i => 𝓞 K ⧸ S.p s j i)
      (S.mass_pos s) (S.norm_pos s) (S.mass_le s) (S.upper s)).2.2 j i
  · intro s j
    change (∑ i, (Ideal.absNorm (S.p s j i) : ℝ)⁻¹) ≤ _
    simp_rw [← ideal_quotient_card]
    exact (reciprocal_bound (S.I s) (S.x s) (Z := fun j i => 𝓞 K ⧸ S.p s j i)
      (S.norm_pos s) (S.lower s) j).trans (S.small_cell s j)

variable (D : SeedFamily K) {a : ℝ}

theorem EntropySlots.prefix_minimum (ha : 0 < a)
    (hseed : ∀ x, a ≤ (Ideal.absNorm (D.seedIdeal x) : ℝ))
    (u : PrefixPath ↥D.P S.I) :
    a * S.spanSize (prefixTuple u) ≤
      (Ideal.absNorm (D.seedIdeal u.1) : ℝ) * ∏ s, (Ideal.absNorm (S.ideals ⟨s,u.2 s⟩) : ℝ) := by
  refine mul_le_mul (hseed u.1) ?_ (S.spanSize_pos _).le (ha.le.trans (hseed u.1))
  refine Finset.prod_le_prod₀ (fun s _ => (S.norm_pos s _).le) fun s _ => ?_
  change _ ≤ (Ideal.absNorm (S.p s (u.2 s).1 (u.2 s).2) : ℝ)
  rw [← ideal_quotient_card]
  exact S.lower _ _ _

def EntropySlots.seedPaths (ha : 0 < a)
    (hseed : ∀ x, a ≤ (Ideal.absNorm (D.seedIdeal x) : ℝ))
    (hp : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)))
    (hc : IsCoprime D.q (⨅ t, S.ideals t))
    (hg : ∀ t, ∃ z : 𝓞 K, Ideal.span {z} = S.ideals t) :
    SeedPaths D S.ideals where
  nz := S.ne
  pair := hp
  coprime := hc
  p s := slotWeights (S.I s) (S.x s)
  pos s := (weight_bounds (S.I s) (S.x s) (Z := fun j i => 𝓞 K ⧸ S.p s j i)
    (S.mass_pos s) (S.norm_pos s) (S.mass_le s) (S.upper s)).2.1
  mass s := (weight_bounds (S.I s) (S.x s) (Z := fun j i => 𝓞 K ⧸ S.p s j i)
    (S.mass_pos s) (S.norm_pos s) (S.mass_le s) (S.upper s)).1
  r t := (hg t).choose
  gen t := (hg t).choose_spec
  η _ := 1
  scale j := a * S.spanSize j
  positive j := mul_pos ha (S.spanSize_pos j)
  minimum := S.prefix_minimum D ha hseed

theorem EntropySlots.prefix_shape (F : PrefixFrame S.ideals m)
    (hseed : ∀ x, (Ideal.absNorm (m x) : ℝ) ≤ a)
    (hu : ∀ b : S.Tuple, ∀ d : ∀ s, S.I s (b s),
      (∏ s, (Ideal.absNorm (S.p s (b s) (d s)) : ℝ)) ≤ 3/2*S.spanSize b)
    (u : PrefixPath B S.I) :
    (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ a * (3/2*S.spanSize (prefixTuple u)) := by
  rw [F.factor,map_mul,map_prod,Nat.cast_mul,Nat.cast_prod]
  exact mul_le_mul (hseed u.1) (hu (prefixTuple u) (fun s => (u.2 s).2))
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (hseed u.1))

end SarnakK.OrdinaryLaw
