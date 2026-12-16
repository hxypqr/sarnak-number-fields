module

public import SarnakK.PrefixBridgeBoxes
public import SarnakK.SeedState

/-!
# Building the prefix from the entropy seed

A path starts with the original reciprocal-norm draw. The uncut
weight is the normalized number of seed divisors. Cutting it removes
exactly the two tails of the divisor-biased law. A unit correction
of the composite generator leaves the ideal factorization unchanged.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Seed CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] (D : SeedFamily K)

def SeedFamily.seedIdeal (x : ↥D.P) : Ideal (𝓞 K) := Ideal.span {x.val}

theorem SeedFamily.seed_ne (x : ↥D.P) : D.seedIdeal x ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (D.nonzero x x.property)

theorem SeedFamily.seed_le (x : ↥D.P) : D.q ≤ D.seedIdeal x := D.resolves x x.property

def SeedFamily.seedMass (x : ↥D.P) : ℝ := D.mass⁻¹ * invNorm x.val

theorem SeedFamily.seed_pos (x : ↥D.P) : 0 ≤ D.seedMass x :=
  mul_nonneg (inv_nonneg.mpr D.pos.le) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem SeedFamily.seed_total : ∑ x, D.seedMass x = 1 := by
  unfold seedMass
  rw [← Finset.mul_sum,Finset.sum_coe_sort,D.mass_eq,inv_mul_cancel₀ D.pos.ne']

theorem prefix_seed_mark {q : Ideal (𝓞 K)} {x : 𝓞 K} (hx : x ≠ 0) (h : q ≤ Ideal.span {x})
    (z : 𝓞 K ⧸ q) (μ : ℝ) : (μ⁻¹ * invNorm x) * idealMark h z =
      μ⁻¹ * (if Ideal.Quotient.mk q x ∣ z then 1 else 0) := by
  have hn : (Ideal.absNorm (Ideal.span {x}) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hx))
  rw [invNorm,idealMark,quotient_dvd h]
  split
  · rw [mul_assoc,inv_mul_cancel₀ hn]
  · simp

theorem SeedFamily.seed_weight (z : 𝓞 K ⧸ D.q) :
    initialPrefixWeight D.seedIdeal D.seed_le D.seedMass z =
      D.mass⁻¹ * weakCount D.q D.P id z := by
  unfold initialPrefixWeight weakCount
  rw [← Finset.sum_coe_sort D.P,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact prefix_seed_mark (D.nonzero i.val i.property) (D.resolves i.val i.property) z D.mass

theorem SeedFamily.seed_cut (z : 𝓞 K ⧸ D.q) :
    firstWeight D.q D.P id D.mass D.low D.high z ≤
      initialPrefixWeight D.seedIdeal D.seed_le D.seedMass z := by
  rw [D.seed_weight]
  unfold firstWeight
  split
  · exact le_rfl
  · refine mul_nonneg (inv_nonneg.mpr D.pos.le) ?_
    unfold weakCount
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

variable {S : Type} [Fintype S] [DecidableEq S]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {P : Labels J I → Ideal (𝓞 K)}

structure SeedPaths (D : SeedFamily K) (P : Labels J I → Ideal (𝓞 K)) where
  nz : ∀ t, P t ≠ ⊥
  pair : Pairwise (fun i j => IsCoprime (P i) (P j))
  coprime : IsCoprime D.q (⨅ t, P t)
  p : ∀ s, J s → ℝ
  pos : ∀ s j, 0 ≤ p s j
  mass : ∀ s, ∑ j, p s j = 1
  r : Labels J I → 𝓞 K
  gen : ∀ t, Ideal.span {r t} = P t
  η : PrefixPath ↥D.P I → (𝓞 K)ˣ
  scale : (∀ s, J s) → ℝ
  positive : ∀ j, 0 < scale j
  minimum : ∀ u : PrefixPath ↥D.P I, scale (prefixTuple u) ≤
    (Ideal.absNorm (D.seedIdeal u.1) : ℝ) * ∏ s, (Ideal.absNorm (P ⟨s,u.2 s⟩) : ℝ)

variable {D} (G : SeedPaths D P)

def SeedPaths.d (u : PrefixPath ↥D.P I) : 𝓞 K :=
  (G.η u : 𝓞 K) * (u.1.val * ∏ s, G.r ⟨s,u.2 s⟩)

omit [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] in
theorem SeedPaths.factor (u : PrefixPath ↥D.P I) :
    Ideal.span {G.d u} = D.seedIdeal u.1 * ∏ s, P ⟨s,u.2 s⟩ := by
  rw [d,Ideal.span_singleton_mul_left_unit (G.η u).isUnit,
    ← Ideal.span_singleton_mul_span_singleton,← Ideal.prod_span_singleton]
  simp only [G.gen,SeedFamily.seedIdeal]

omit [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] in
theorem SeedPaths.minimum_d (u : PrefixPath ↥D.P I) :
    G.scale (prefixTuple u) ≤ (Ideal.absNorm (Ideal.span {G.d u}) : ℝ) := by
  rw [G.factor,map_mul,map_prod,Nat.cast_mul,Nat.cast_prod]
  exact G.minimum u

def SeedPaths.frame : PrefixFrame P D.seedIdeal where
  nz := G.nz
  pair := G.pair
  start := D.seed_ne
  c := D.q
  hc := D.ne
  cm := D.seed_le
  coprime := G.coprime
  a := D.seedMass
  apos := D.seed_pos
  amass := D.seed_total
  W := firstWeight D.q D.P id D.mass D.low D.high
  keep z := (firstWeight_bounds (B := D.P) (d := id) (U := D.low) D.pos
    (D.low_pos.le.trans D.ordered) z).1
  truncate := D.seed_cut
  units := fun t ht z => firstWeight_unit t ht z
  p := G.p
  pos := G.pos
  mass := G.mass
  d := G.d
  factor := G.factor
  scale := G.scale
  positive := G.positive
  minimum := G.minimum_d

omit [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] in
theorem SeedPaths.missing_eq :
    letI := @Fintype.ofFinite (𝓞 K ⧸ D.q)
      ((Ideal.absNorm_ne_zero_iff D.q).mp (Ideal.absNorm_eq_zero_iff.not.mpr D.ne))
    let W := weakCount D.q D.P id
    G.frame.missing =
      seedProb D.q D.P id D.mass (fun z => if W z < D.low then 1 else 0) +
      seedProb D.q D.P id D.mass (fun z => if D.high < W z then 1 else 0) := by
  intro W
  let _ := @Fintype.ofFinite (𝓞 K ⧸ D.q)
    ((Ideal.absNorm_ne_zero_iff D.q).mp (Ideal.absNorm_eq_zero_iff.not.mpr D.ne))
  change 1 - (𝔼 z, firstWeight D.q D.P id D.mass D.low D.high z) = _
  have h := weight_integral (d := id) D.resolves D.nonzero D.mass_eq D.pos
    D.low D.high D.ordered
  dsimp only at h
  unfold W
  linarith only [h]

end SarnakK.OrdinaryLaw
