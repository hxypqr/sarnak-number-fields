module

public import SarnakK.PrefixBridgeResidue
public import SarnakK.RowBridgePrefix

/-!
# Encoding the common observation on a sliding cube

Only one starting residue and one record per prefix are transmitted.
The records decode the original upper observation on the dilated
sites. The sign, shift and division by the fluctuating total weight
are handled by the decoder.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter RecordFit PrimeTransfer
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {ι : Type} {D : PrefixBundle e ι}

theorem PrefixResidues.positive (W : PrefixResidues D) (i : ι) (z : 𝓞 K ⧸ W.q i) :
    0 ≤ W.f i z := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  have h := D.nonneg i (0,state e a)
  rw [W.repr] at h
  simpa only [readIdeal_state] using h

theorem prefixValue_scaled [Fintype ι] [Nonempty ι] (w a : ι → ℝ) :
    prefixValue (fun i => (Fintype.card ι : ℝ) * w i) a = prefixAverage w a := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [prefixValue,sites,common,prefixAverage,Fintype.expect_eq_sum_div_card,
    mul_assoc,← Finset.mul_sum,mul_div_cancel_left₀ _ hc]

structure PrefixCards (D : PrefixBundle e ι) where
  W : PrefixResidues D
  q : Ideal (𝓞 K)
  ne : q ≠ ⊥
  [residue : Fintype (𝓞 K ⧸ q)]
  le : ∀ i, q ≤ W.q i
  J : ι → Type
  [codes : ∀ i, Fintype (J i)]
  [hasCode : ∀ i, Nonempty (J i)]
  f : ∀ i, J i → 𝓞 K → ℝ
  bound : ∀ i j x, |f i j x| ≤ 1
  pick : TimedOrbit K → ∀ i, J i

variable (B : PrefixCards D)

def PrefixCards.decodes (P : ℕ) (μ : Measure Y) : Prop :=
  ∀ᵐ y ∂μ, ∀ x ∈ cube e P, ∀ i, B.f i (B.pick y i) x =
    D.C i (timedShift e (D.d i * x) (timedDilate e (D.d i) y))

variable [Fintype ι] [Nonempty ι]

def PrefixCards.book : PrefixBook K where
  q := B.q
  ne := B.ne
  residue := B.residue
  I := ι
  indices := inferInstance
  inh := inferInstance
  J := B.J
  codes := B.codes
  hasCode := B.hasCode
  w z i := (Fintype.card ι : ℝ) * B.W.read B.le z i
  f i j x := -weight .liouville (D.d i) * B.f i j x
  pos z i := mul_nonneg (Nat.cast_nonneg _) (B.W.positive i _)
  bound i j x := by
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (B.bound i j x)).trans
      (abs_weight_le_one _ _)

def PrefixCards.encode (y : Y) : B.book.Code := B.book.encode e B.pick y

set_option maxHeartbeats 900000 in
theorem PrefixCards.word_eq {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    (h : TimedSamples e Ω R l μ) {P : ℕ} (hc : B.decodes P μ) :
    ∀ᵐ y ∂μ, ∀ x ∈ cube e P, B.book.word (B.encode y) x = D.observe (timedShift e x y) := by
  filter_upwards [B.W.read_shift B.ne B.le h,hc] with y hy hd x hx
  change prefixValue
    (fun i => (Fintype.card ι : ℝ) * B.W.read B.le
      (readIdeal e B.q B.ne y.2 + Ideal.Quotient.mk B.q x) i)
    (fun i => -weight .liouville (D.d i) * B.f i (B.pick y i) x) = _
  rw [prefixValue_scaled]
  refine congrArg₂ prefixAverage (funext (hy x)) ?_
  funext i
  rw [hd x hx i,PrefixBundle.word,timedDilate_shift e (D.ne i)]

end SarnakK.OrdinaryLaw
