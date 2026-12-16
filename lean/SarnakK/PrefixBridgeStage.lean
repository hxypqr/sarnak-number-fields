module

public import SarnakK.PrefixBridgeStorage
public import SarnakK.PrefixBridgeTop

/-!
# Recovery from aligned dictionaries on the enlarged windows

Each cell tuple has one marked word on its upper window. A finite
family of divisor choices leads to that tuple. The construction
below turns their separate aligned dictionaries into one codebook,
transfers the marked errors to the source and accounts for the mass
removed by truncating the initial weight.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {L : UpperBox e Ω R U A} {P : ℕ}

structure PrefixStage (L : UpperBox e Ω R U A) (P : ℕ) where
  pos : 0 < P
  available : Nonempty ↥(A.T P)
  I : Type
  [finite : Fintype I]
  [inh : Nonempty I]
  D : PrefixBundle e I
  B : PrefixStorage D
  fits : ∀ i, ∀ x ∈ cube e P, D.d i * x ∈ centredBox e (B.M * B.H i)
  along : ∀ i, IsCoprime (B.W.q i) (Ideal.span {D.d i})
  across : ∀ p ∈ A.T P, ∀ i, IsCoprime (B.W.q i) (Ideal.span {p})
  J : Type
  [cells : Fintype J]
  g : I → J
  inner : J → Set (Fin (Module.finrank ℚ K) → ℝ)
  outer : J → Set (Fin (Module.finrank ℚ K) → ℝ)
  ρ : J → FiniteMeasure (TimedOrbit K)
  σ : J → FiniteMeasure (TimedOrbit K)
  G : ∀ b, PrefixGroup D (Finset.univ.filter fun i => g i = b) (ρ b : Measure (TimedOrbit K))
  lower : ∀ b, TimedSamples e (inner b) R (U : Filter ℕ) (ρ b : Measure (TimedOrbit K))
  upper : ∀ b, TimedSamples e (outer b) R (U : Filter ℕ) (σ b : Measure (TimedOrbit K))
  bounded : ∀ b, Bornology.IsBounded (inner b)
  regular : ∀ b, volume (frontier (inner b)) = 0
  bounded' : ∀ b, Bornology.IsBounded (outer b)
  cover : ∀ i, closedBall 0 (3 * L.B) ⊆ (timeMul e (D.d i)) ⁻¹' (inner (g i))
  enlarge : ∀ b, ∀ p ∈ A.T P, inner b ⊆ (timeMul e p) ⁻¹' (outer b)
  invariant : ∀ b, ∀ p ∈ A.T P, ∀ᵐ y ∂(ρ b : Measure (TimedOrbit K)),
    (G b).base (timedDilate e p y) = (G b).base y

variable (S : PrefixStage L P)

def PrefixStage.cost : ℝ :=
  letI := S.finite
  S.B.cost

def PrefixStage.variance : ℝ :=
  letI := S.finite
  S.B.cards.variance

def PrefixStage.loss : ℝ :=
  letI := S.cells
  ∑ b, ((S.G b).top (A.T P) (3/4 * (P : ℝ)^dK) (S.σ b) + (S.G b).discard)

def PrefixStage.error : ℝ :=
  letI := S.finite
  𝔼 p : ↥(A.T P), S.D.windowCost (fun i => S.ρ (S.g i)) p.val

theorem PrefixStage.error_nonneg : 0 ≤ S.error := by
  let _ := S.finite
  exact Finset.expect_nonneg fun p _ => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun y => mul_nonneg (markBase_nonneg _ _ _)
      (mul_nonneg (S.D.nonneg i y) (sq_nonneg _))

theorem PrefixStage.error_le (hR : Tendsto R (U : Filter ℕ) atTop) :
    S.error ≤ S.loss := by
  let _ := S.finite
  let _ := S.cells
  let _ := S.available
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr S.pos
  exact S.D.windowCost_le S.g (A.T P) S.ρ S.σ S.G S.lower S.bounded S.regular hR
    S.upper S.bounded' (fun p h => (A.bounds P p h).1) S.enlarge S.invariant
    (show 0 < 3/4 * (P : ℝ)^dK from by positivity)
    (fun i => (A.bounds P _ i.property).2.1)

theorem prefix_normalized_bound {β : Type} [Fintype β] (c u l E m : β → ℝ)
    {d δ η : ℝ} (hd : 0 ≤ d) (hc : ∀ b, 0 ≤ c b) (hl : ∀ b, 0 ≤ l b)
    (he : ∀ b, E b ≤ u b * δ) (hm : ∀ b, m b ≤ η) :
    (∑ b, (c b * (E b / d) + c b * (4 * (l b * m b)))) ≤
      (∑ b, c b * (u b / d)) * δ + (∑ b, c b * l b) * (4 * η) := by
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (he b) hd)
      (hc b)).trans_eq ?_
    ring
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hm b) (hl b)) (by norm_num : (0:ℝ) ≤ 4)) (hc b)).trans_eq ?_
    ring

theorem prefix_loss_limit {loss U L δ η : ℕ → ℝ} {C : ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hδ₀ : ∀ n, 0 ≤ δ n) (hη₀ : ∀ n, 0 ≤ η n)
    (hu : ∀ n, U n ≤ C) (hl : ∀ n, L n ≤ C)
    (h₀ : ∀ n, 0 ≤ loss n) (h : ∀ n, loss n ≤ U n * δ n + L n * (4 * η n)) :
    Tendsto loss atTop (𝓝 0) := by
  have ht := (hδ.const_mul C).add ((hη.const_mul 4).const_mul C)
  simp only [mul_zero,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht h₀
    (fun n => (h n).trans (add_le_add (mul_le_mul_of_nonneg_right (hu n) (hδ₀ n))
      (mul_le_mul_of_nonneg_right (hl n) (mul_nonneg (by norm_num) (hη₀ n)))))

def PrefixStage.upperMass : ℝ :=
  letI := S.cells
  ∑ b, (S.G b).coeff * ((S.σ b : Measure Y).real Set.univ / (3/4 * (P : ℝ)^dK))

def PrefixStage.lowerMass : ℝ :=
  letI := S.cells
  ∑ b, (S.G b).coeff * (S.ρ b : Measure Y).real Set.univ

def PrefixStage.removed (b : S.J) : ℝ :=
  letI := (S.G b).fq
  1 - 𝔼 z, (S.G b).W z

def PrefixStage.marked (b : S.J) : ℝ :=
  ∫ y, markedError e (A.T P) (S.G b).base (S.G b).C (prediction (S.σ b) 0)
    y ∂(S.σ b : Measure Y)

theorem PrefixStage.loss_le {δ η : ℝ}
    (he : ∀ b, S.marked b ≤ (S.σ b : Measure Y).real Set.univ * δ)
    (hm : ∀ b, S.removed b ≤ η) :
    S.loss ≤ S.upperMass * δ + S.lowerMass * (4 * η) := by
  let _ := S.cells
  exact prefix_normalized_bound (fun b => (S.G b).coeff)
    (fun b => (S.σ b : Measure Y).real Set.univ)
    (fun b => (S.ρ b : Measure Y).real Set.univ) S.marked S.removed
    (show 0 ≤ 3/4 * (P : ℝ)^dK from by positivity)
    (fun b => (S.G b).nonneg) (fun _ => measureReal_nonneg) he hm

theorem prefix_stage_loss_limit {P : ℕ → ℕ} (S : ∀ n, PrefixStage L (P n))
    (hR : Tendsto R (U : Filter ℕ) atTop) {C : ℝ} {δ η : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hδ₀ : ∀ n, 0 ≤ δ n) (hη₀ : ∀ n, 0 ≤ η n)
    (hu : ∀ n, (S n).upperMass ≤ C) (hl : ∀ n, (S n).lowerMass ≤ C)
    (he : ∀ n b, (S n).marked b ≤ ((S n).σ b : Measure Y).real Set.univ * δ n)
    (hm : ∀ n b, (S n).removed b ≤ η n) :
    Tendsto (fun n => (S n).loss) atTop (𝓝 0) :=
  prefix_loss_limit hδ hη hδ₀ hη₀ hu hl
    (fun n => (S n).error_nonneg.trans ((S n).error_le hR))
    (fun n => (S n).loss_le (he n) (hm n))

set_option maxHeartbeats 1200000 in
def PrefixScheme.ofStages {P : ℕ → ℕ} (S : ∀ n, PrefixStage L (P n))
    (hP : Tendsto P atTop atTop) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hr : Tendsto (fun n => (S n).cost * Real.log (P n : ℝ) /
      (P n : ℝ)^dK) atTop (𝓝 0))
    (hv : Tendsto (fun n => (S n).variance) atTop (𝓝 0))
    (hl : Tendsto (fun n => (S n).loss) atTop (𝓝 0)) : PrefixScheme L := by
  letI := fun n => (S n).finite
  letI := fun n => (S n).inh
  exact {
    P := P
    large := hP
    available := fun n => (S n).available
    I := fun n => (S n).I
    finite := fun n => (S n).finite
    inh := fun n => (S n).inh
    D := fun n => (S n).D
    B := fun n => (S n).B.cards
    decode := fun n => (S n).B.decodes (S n).fits (L.law (P n))
    along := fun n => (S n).along
    across := fun n => (S n).across
    Ψ := fun n i => (S n).inner ((S n).g i)
    ν := fun n i => (S n).ρ ((S n).g i)
    samples := fun n i => (S n).lower ((S n).g i)
    bounded := fun n i => (S n).bounded ((S n).g i)
    cover := fun n => (S n).cover
    rate := by
      refine hr.congr' (Eventually.of_forall fun n => ?_)
      exact congrArg (fun z : ℝ => z * Real.log (P n : ℝ) / (P n : ℝ)^dK)
        (S n).B.cost_eq.symm
    variance := hv
    small := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => (S n).error_nonneg) (fun n => (S n).error_le hR)
  }

end SarnakK.OrdinaryLaw