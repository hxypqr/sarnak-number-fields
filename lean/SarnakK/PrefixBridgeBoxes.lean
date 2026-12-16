module

public import SarnakK.PrefixBridgeWords
public import SarnakK.RowEnclosure

/-!
# Prefix windows from one fixed sequence of sampled boxes

For a tuple of cells take an integral scale k bounding three times
the operator norm of every multiplier in that tuple. Its inner law
is the existing sample at k and its upper law is the sample at 3Nk.
The same scale controls tile coverage and the total weighted mass.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer Metric CellLaw Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A₀ : BallSupply K} {L : UpperBox e Ω R U A₀}

/-- Equality of the indexing finsets suffices when the two filters
use different decision procedures. Keep all the analytic data unchanged. -/
def PrefixGroup.reindex {ι : Type} {D : PrefixBundle e ι} {s t : Finset ι}
    {μ : Measure (TimedOrbit K)} (A : PrefixGroup D s μ) (h : s = t) :
    PrefixGroup D t μ where
  q := A.q
  p := A.p
  hq := A.hq
  hp := A.hp
  hc := A.hc
  fq := A.fq
  fp := A.fp
  G := A.G
  W := A.W
  L := A.L
  keep := A.keep
  le := A.le
  pos := A.pos
  full := A.full
  mean := A.mean
  coeff := A.coeff
  nonneg := A.nonneg
  C := A.C
  meas := A.meas
  bound := A.bound
  agree i hi := A.agree i (h.symm ▸ hi)
  transfer := by rw [← h]; exact A.transfer

theorem prefix_top_balance (e : Coordinates K) :
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
    ∀ A : BallSupply K, ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
    ∀ N : ℕ, ∀ p ∈ A.T N, ∀ x : V, ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖ := by
  obtain ⟨G,hG,h⟩ := timeMul_balance e
  refine ⟨G,hG,?_⟩
  intro A hA N p hp x
  have hn := ((A.full N p).mp hp).1
  have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have he : arch K (N : 𝓞 K) = (N : ℝ) • (1 : mixedEmbedding.mixedSpace K) := by
    rw [map_natCast,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_one]
  have hu : (N : ℝ)⁻¹ • arch K (N : 𝓞 K) ∈ G := by
    rw [he,inv_smul_smul₀ hn'.ne']
    exact mem_of_mem_nhds hG
  have hv := h N hn N p hu (hA ((A.full N p).mp hp).2.2) x
  rw [timeMul_natCast,norm_smul,Real.norm_of_nonneg hn'.le,← mul_assoc] at hv
  exact hv

theorem prefix_inner_cover {B : ℝ} (hB : 0 ≤ B) {d : 𝓞 K} {k : ℕ}
    (hd : 3 * ‖timeMul e d‖ ≤ k) :
    closedBall (0 : V) (3*B) ⊆ (timeMul e d) ⁻¹' closedBall 0 (B*k) := by
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  rw [Set.mem_preimage,mem_closedBall,dist_zero_right]
  refine ((timeMul e d).le_opNorm x).trans
    ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hd hB]

theorem prefix_outer_cover {B : ℝ} {p : 𝓞 K} {k N : ℕ}
    (hp : ∀ x : V, ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖) :
    closedBall (0 : V) (B*k) ⊆ (timeMul e p) ⁻¹' closedBall 0 (B*((3*N*k : ℕ) : ℝ)) := by
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  rw [Set.mem_preimage,mem_closedBall,dist_zero_right]
  refine ((hp x).trans (mul_le_mul_of_nonneg_left hx (by positivity))).trans_eq ?_
  push_cast
  ring

theorem prefix_site_cover {M : ℝ} (hM : 0 ≤ M) {d : 𝓞 K} {k N H : ℕ}
    (hd : 3 * ‖timeMul e d‖ ≤ k) (hl : (k : ℝ)*N ≤ M*H)
    {x : 𝓞 K} (hx : x ∈ cube e N) : d*x ∈ centredBox e (M*H) := by
  have hh : ‖timeMul e d‖ ≤ k := by linarith only [hd,norm_nonneg (timeMul e d)]
  rw [raw_centred e (by positivity),← timeMul_raw]
  exact ((timeMul e d).le_opNorm _).trans
    ((mul_le_mul hh (cube_raw e hx) (norm_nonneg _) (Nat.cast_nonneg _)).trans hl)

theorem prefix_weighted_mass {ι : Type} [Fintype ι] (p s r : ι → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1) (hs : ∀ j, 0 < s j)
    {Q C : ℝ} (hq : 0 ≤ Q) (hl : ∀ j, r j ≤ C * s j) :
    (∑ j, (p j / s j) * (Q * r j)) ≤ Q * C := by
  calc
    _ ≤ ∑ j, p j * (Q * C) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl j) hq)
        (div_nonneg (hp j) (hs j).le)).trans_eq ?_
      have h := hs j
      field_simp
    _ = _ := by rw [← Finset.sum_mul,hm,one_mul]

theorem prefix_box_ratio (D N k : ℕ) (hN : 0 < N) (w s b : ℝ) :
    w / s * ((b * ((3*N*k : ℕ) : ℝ)^D) / (3/4 * (N : ℝ)^D)) =
      (4/3 * (3:ℝ)^D) * (w / s * (b * (k : ℝ)^D)) := by
  have h : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  push_cast
  rw [mul_pow,mul_pow]
  field_simp

theorem prefix_tuple_mass {S : Type} [Fintype S] [DecidableEq S] {J : S → Type}
    [∀ s, Fintype (J s)] (p : ∀ s, J s → ℝ) (hp : ∀ s, ∑ j, p s j = 1) :
    (∑ j : (∀ s, J s), ∏ s, p s (j s)) = 1 := by
  rw [← Fintype.prod_sum p]
  simp only [hp,Finset.prod_const_one]

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} {F : PrefixFrame P m}
    {B : (∀ s, J s) → PrefixAligned e} {N : ℕ}

structure PrefixBoxes (L : UpperBox e Ω R U A₀) (N : ℕ) (F : PrefixFrame P m)
    (B : (∀ s, J s) → PrefixAligned e) where
  positive : 0 < N
  available : Nonempty ↥(A₀.T N)
  top : ∀ p ∈ A₀.T N, ∀ x : V, ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖
  start : ∀ p ∈ A₀.T N, IsCoprime F.c (Ideal.span {p})
  cells : ∀ p ∈ A₀.T N, IsCoprime (⨅ t, P t) (Ideal.span {p})
  k : (∀ s, J s) → ℕ
  pos : ∀ j, 0 < k j
  bound : ∀ u, 3 * ‖timeMul e (F.d u)‖ ≤ k (prefixTuple u)
  M : ℝ
  nonneg : 0 ≤ M
  length : ∀ j, (k j : ℝ) * N ≤ M * (B j).H

variable [∀ t, Fintype (𝓞 K ⧸ P t)] [∀ t, Nontrivial (𝓞 K ⧸ P t)]
    [∀ s j, Nontrivial (I s j)] (X : PrefixBoxes L N F B)

set_option maxHeartbeats 1800000 in
def PrefixBoxes.stage : PrefixStage L N where
  pos := X.positive
  available := X.available
  I := PrefixPath A I
  finite := inferInstance
  inh := F.hasPaths
  D := F.bundle B
  B := F.storage B X.nonneg
  fits u _ hx := prefix_site_cover X.nonneg (X.bound u) (X.length _) hx
  along := F.along
  across b hb u := exclusionLevel_across P u (X.cells b hb)
  J := ∀ s, J s
  cells := inferInstance
  g := prefixTuple
  inner j := closedBall 0 (L.B * X.k j)
  outer j := closedBall 0 (L.B * ((3*N*X.k j : ℕ) : ℝ))
  ρ j := L.law (X.k j)
  σ j := L.law (3*N*X.k j)
  G j := (F.group B j (L.samples (X.k j))).reindex (by
    ext u
    simp only [tupleRecords,Finset.mem_filter]
    exact Iff.rfl)
  lower j := L.samples (X.k j)
  upper j := L.samples (3*N*X.k j)
  bounded _ := isBounded_closedBall
  regular _ := (convex_closedBall _ _).addHaar_frontier volume
  bounded' _ := isBounded_closedBall
  cover u := prefix_inner_cover L.pos.le (X.bound u)
  enlarge _ p hp := prefix_outer_cover (X.top p hp)
  invariant j p hp := Eventually.of_forall
    (F.group_invariant B j (L.samples (X.k j)) p (X.start p hp) (X.cells p hp))

theorem PrefixBoxes.variance : X.stage.variance = F.variance := rfl

set_option maxHeartbeats 1200000 in
theorem PrefixBoxes.lowerMass_le (hR : Tendsto R (U : Filter ℕ) atTop)
    {C : ℝ} (hk : ∀ j, (X.k j : ℝ)^dK ≤ C * F.scale j) :
    X.stage.lowerMass ≤ (2*L.B)^dK * C := by
  change (∑ j : (∀ s, J s), ((∏ s, F.p s (j s)) / F.scale j) *
      (L.law (X.k j) : Measure Y).real Set.univ) ≤ _
  have he (j) := L.mass hR (X.pos j)
  simp only [he]
  exact prefix_weighted_mass (fun j : (∀ s, J s) => ∏ s, F.p s (j s)) F.scale
    (fun j => (X.k j : ℝ)^dK) (fun j => Finset.prod_nonneg fun s _ => F.pos s (j s))
    (prefix_tuple_mass F.p F.mass) F.positive
    (pow_nonneg (mul_nonneg (by norm_num) L.pos.le) _) hk

set_option maxHeartbeats 1200000 in
theorem PrefixBoxes.upperMass_eq (hR : Tendsto R (U : Filter ℕ) atTop) :
    X.stage.upperMass = (4/3 * (3:ℝ)^dK) * X.stage.lowerMass := by
  change (∑ j : (∀ s, J s), ((∏ s, F.p s (j s)) / F.scale j) *
      ((L.law (3*N*X.k j) : Measure Y).real Set.univ / (3/4 * (N : ℝ)^dK))) =
    (4/3 * (3:ℝ)^dK) * (∑ j : (∀ s, J s), ((∏ s, F.p s (j s)) / F.scale j) *
      (L.law (X.k j) : Measure Y).real Set.univ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : 0 < 3*N*X.k j := Nat.mul_pos (Nat.mul_pos (by decide) X.positive) (X.pos j)
  rw [L.mass hR hn,L.mass hR (X.pos j)]
  exact prefix_box_ratio dK N _ X.positive _ _ _

def PrefixFrame.missing (F : PrefixFrame P m) : ℝ :=
  letI := @Fintype.ofFinite (𝓞 K ⧸ F.c)
    ((Ideal.absNorm_ne_zero_iff F.c).mp (Ideal.absNorm_eq_zero_iff.not.mpr F.hc))
  1 - 𝔼 z, F.W z

theorem PrefixBoxes.removed_eq (j : ∀ s, J s) : X.stage.removed j = F.missing := rfl

set_option maxHeartbeats 1200000 in
theorem PrefixBoxes.marked_eq (j : ∀ s, J s) :
    X.stage.marked j =
      ∫ y, markedError e (A₀.T N)
        (fun z => F.W (readIdeal e F.c F.hc z.2) *
          prefixCellWeight P (iInf_le P) j (readIdeal e _ F.period_ne z.2))
        (B j).word (prediction (L.law (3*N*X.k j)) 0) y
          ∂(L.law (3*N*X.k j) : Measure Y) := rfl

end SarnakK.OrdinaryLaw