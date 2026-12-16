module

public import SarnakK.PrefixBridgeFrame
public import SarnakK.PrefixBridgeFit
public import SarnakK.PrefixBridgeStage

/-!
# A prefix family with an aligned dictionary for each cell tuple

The selected dictionaries are indexed by the cells, while the final
code must also know the initial divisor and every first label. The
weights below use the reduced period for their own record and are
encoded against one common starting residue.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer Metric CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "Y" => TimedOrbit K

structure PrefixAligned (e : Coordinates K) where
  H : ℕ
  pos : 0 < H
  start : ModRing K H
  J : Type
  [finite : Fintype J]
  [inh : Nonempty J]
  f : J → ↥(cube e H) → ℝ
  bound : ∀ j x, |f j x| ≤ 1
  pick : TimedOrbit K → J
  read : ∀ x, Measurable (fun y => f (pick y) x)

def PrefixAligned.word (B : PrefixAligned e) : Y → ℝ :=
  alignWord e (aligned_modulus_ne K B.pos) B.start Subtype.val
    (cube_transversal e B.pos) (fun y => B.f (B.pick y))

theorem PrefixAligned.word_measurable (B : PrefixAligned e) : Measurable B.word :=
  alignWord_measurable e (aligned_modulus_ne K B.pos) B.start Subtype.val
    (cube_transversal e B.pos) (words := fun y => B.f (B.pick y)) B.read

theorem PrefixAligned.word_bound (B : PrefixAligned e) (y : Y) : |B.word y| ≤ 1 :=
  alignWord_bound e (aligned_modulus_ne K B.pos) B.start Subtype.val
    (cube_transversal e B.pos) (words := fun y => B.f (B.pick y)) (fun z => B.bound (B.pick z)) y

def PrefixAligned.ofPublic {H : ℕ} (hH : 0 < H) (a : ModRing K H)
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) [Fintype (𝓞 K ⧸ q)]
    {J : Type} [Fintype J] [Nonempty J] {T : Finset (𝓞 K)} [Nonempty ↥T]
    (A : (𝓞 K ⧸ q) → J → ↥(cube e H) → ↥T → ℝ) (pick : Y → J)
    (hA : ∀ b j x i, |A b j x i| ≤ 1)
    (hm : ∀ j, MeasurableSet {y | pick y = j}) : PrefixAligned e where
  H := H
  pos := hH
  start := a
  J := (𝓞 K ⧸ q) × J
  finite := inferInstance
  inh := inferInstance
  f := prefixFitWord A
  bound := prefixFitWord_bound hA
  pick := prefixFitPick e hq pick
  read := publicWords_measurable e hq A hm

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} (F : PrefixFrame P m)
    [∀ t, Fintype (𝓞 K ⧸ P t)] [∀ t, Nontrivial (𝓞 K ⧸ P t)]
    (B : (∀ s, J s) → PrefixAligned e)

def PrefixFrame.bundle : PrefixBundle e (PrefixPath A I) where
  d := F.d
  ne := F.nonzero
  w u y := F.atom u (readIdeal e (exclusionLevel P u) (F.level_ne u) y.2)
  wmeas u := by
    let _ := timed_borel K
    exact ((continuous_readIdeal e (exclusionLevel P u) (F.level_ne u) (F.atom u)).comp
      (continuous_snd : Continuous (fun y : Y => y.2))).measurable
  nonneg u y := F.atom_nonneg u (readIdeal e (exclusionLevel P u) (F.level_ne u) y.2)
  cap := F.cap
  bounded u y := F.atom_bounded u (readIdeal e (exclusionLevel P u) (F.level_ne u) y.2)
  C u := (B (prefixTuple u)).word
  meas u := (B (prefixTuple u)).word_measurable
  unit u := (B (prefixTuple u)).word_bound

def PrefixFrame.residues : PrefixResidues (F.bundle B) where
  q := exclusionLevel P
  ne := F.level_ne
  f := F.atom
  invariant := F.atom_unit
  repr _ _ := rfl

def PrefixFrame.storage {M : ℝ} (hM : 0 ≤ M) : PrefixStorage (F.bundle B) where
  W := F.residues B
  q := ⨅ t, P t
  ne := F.period_ne
  residue := F.periodType
  le := period_le_exclusionLevel P
  H u := (B (prefixTuple u)).H
  pos u := (B (prefixTuple u)).pos
  M := M
  nonneg := hM
  a u := (B (prefixTuple u)).start
  J u := (B (prefixTuple u)).J
  codes u := (B (prefixTuple u)).finite
  hasCode u := (B (prefixTuple u)).inh
  f u := (B (prefixTuple u)).f
  bound u := (B (prefixTuple u)).bound
  pick u := (B (prefixTuple u)).pick
  aligned _ := rfl

theorem PrefixFrame.storage_variance {M : ℝ} (hM : 0 ≤ M) :
    (F.storage B hM).cards.variance = F.variance := rfl

variable [∀ s j, Nontrivial (I s j)]
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

set_option maxHeartbeats 1300000 in
def PrefixFrame.group (j : ∀ s, J s) (h : TimedSamples e Ω R l μ) :
    PrefixGroup (F.bundle B) (tupleRecords J I A j) μ := by
  letI := F.periodType
  letI := @Fintype.ofFinite (𝓞 K ⧸ F.c)
    ((Ideal.absNorm_ne_zero_iff F.c).mp (Ideal.absNorm_eq_zero_iff.not.mpr F.hc))
  refine PrefixGroup.ofCells h P F.nz F.pair m F.start F.hc F.cm F.period_ne (iInf_le P)
    F.coprime (exclusionLevel P) F.level_ne (period_le_exclusionLevel P)
    (exclusionLevel_le P) F.p F.pos F.a F.amass (F.bundle B) (fun _ _ => rfl)
    F.factor j (F.positive j) ?_ F.W F.keep F.truncate (B j).word
    (B j).word_measurable (B j).word_bound ?_
  · intro u hu
    have htu : prefixTuple u = j := (Finset.mem_filter.mp hu).2
    rw [← htu]
    exact F.minimum u
  · intro u hu
    have htu : prefixTuple u = j := (Finset.mem_filter.mp hu).2
    exact congrArg (fun x => (B x).word) htu

set_option maxHeartbeats 1000000 in
theorem PrefixFrame.group_invariant (j : ∀ s, J s) (h : TimedSamples e Ω R l μ)
    (b : 𝓞 K) (hc : IsCoprime F.c (Ideal.span {b}))
    (hq : IsCoprime (⨅ t, P t) (Ideal.span {b})) (y : Y) :
    (F.group B j h).base (timedDilate e b y) = (F.group B j h).base y :=
  (F.group B j h).base_dilate b hc hq F.units
    (prefixCellWeight_unit P (iInf_le P) j) y

end SarnakK.OrdinaryLaw