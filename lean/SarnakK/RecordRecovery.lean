module

public import SarnakK.PrimeRecord
public import SarnakK.ProductFit
public import SarnakK.AllLengths
public import SarnakK.Core

/-!
# From marked exterior products to both ordinary conclusions

The input still needed on the ordinary-law side is specified by
`RecordRealization`. It concerns approximation by exterior products,
with a separate one-site fitting cost. No cancellation of a product,
marked or unmarked, is an input to the calculation below.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {ι : Type}

namespace PrimeRecord
variable {e : Coordinates K} {k : ℕ} (D : PrimeRecord e k)

abbrev Period (n : ℕ) := 𝓞 K ⧸ (⨅ i, D.p n i)

abbrev Values (ι : Type) :=
  ∀ n, D.Period n → ↥(D.T n) → ↥(cube e (D.P n)) → ι → ℝ

def hit (n : ℕ) (z : D.Period n) (i : ↥(D.T n)) (x : ↥(cube e (D.P n))) : ℝ :=
  if Quotient.out z + x.val ∈ D.p n i then (Ideal.absNorm (D.p n i) : ℝ) else 0

def predictor (a : ι → 𝓞 K) : D.Values ι :=
  fun n z i x t => D.f n (D.pick n z) (x.val + a t * i.val)

def exterior (s : Finset ι) (V : D.Values ι) (n : ℕ) : ℂ :=
  letI : Fintype (D.Period n) := D.qall n
  𝔼 z : D.Period n, 𝔼 i : ↥(D.T n), 𝔼 x : ↥(cube e (D.P n)),
    (D.hit n z i x : ℂ) * (D.u n i.val * ∏ t ∈ s, (V n z i x t : ℂ))

def gap (s : Finset ι) (a : ι → 𝓞 K) (V : D.Values ι) (n : ℕ) : ℝ :=
  letI : Fintype (D.Period n) := D.qall n
  𝔼 z : D.Period n, 𝔼 i : ↥(D.T n), 𝔼 x : ↥(cube e (D.P n)),
    D.hit n z i x * ∑ t ∈ s, |V n z i x t - D.predictor a n z i x t|

theorem exterior_limit (s : Finset ι) (hs : 2 ≤ s.card)
    (j : ι) (hj : j ∈ s) (a : ι → 𝓞 K) (ha : a j = 0) (hinj : Set.InjOn a ↑s)
    (M : PrimeRecord e s.card) (hk : M.Forms)
    (V : M.Values ι) (hv : ∀ᶠ n in atTop, ∀ z i x t, |V n z i x t| ≤ 1)
    (hfit : Tendsto (M.gap s a V) atTop (𝓝 0)) :
    Tendsto (M.exterior s V) atTop (𝓝 0) := by
  have ht := (M.cancellation s hs j hj a ha hinj hk).add hfit
  rw [zero_add] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [M.amplitude, M.bounded, hv, (tendsto_order.mp ht).2 ε hε]
    with n hu hf hV hn
  let : Fintype (M.Period n) := M.qall n
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ hn
  exact product_fit_bound s (M.hit n) (fun i => M.u n i.val) (V n) (M.predictor a n)
    (fun z i x => by unfold hit; split <;> positivity)
    (fun i => hu _ i.property) hV (fun z _ _ _ => hf (M.pick n z) _)

end PrimeRecord

def evenAverage (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (s : Finset (𝓞 K)) (R : ℝ) : ℝ :=
  (∑ n ∈ region e Ω R, ∏ i ∈ s, weight .liouville (n + i)) / R ^ Module.finrank ℚ K

/-- Open realization step. For any requested accuracy, pass to a
subsequence and approximate the ordinary average by an exterior product.
The time cutoff and normalization may depend on the accuracy. -/
def RecordRealization (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 → ∀ s : Finset (𝓞 K), s.Nonempty → Even s.card →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ ε : ℝ, 0 < ε →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ j ∈ s, ∃ M : PrimeRecord e s.card,
      M.Forms ∧ ∃ V : M.Values (𝓞 K),
        (∀ᶠ n in atTop, ∀ z i x t, |V n z i x t| ≤ 1) ∧
        Tendsto (M.gap s (fun i => i - j) V) atTop (𝓝 0) ∧
        ∃ c : ℂ, ∀ᶠ n in atTop,
          ‖(evenAverage e Ω s (R (φ n)) : ℂ) - c * M.exterior s V n‖ ≤ ε

theorem even_of_records (h : RecordRealization K) : EvenRecovery K := by
  intro e hloc Ω hΩ hb s hne he
  change Tendsto (evenAverage e Ω s) atTop (𝓝 0)
  have hs : 2 ≤ s.card := by
    have hp := Finset.card_pos.mpr hne
    obtain ⟨m,hm⟩ := he
    omega
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hbad
  have hx (n : ℕ) : ∃ r : ℝ, (n : ℝ) ≤ r ∧ ε ≤ dist (evenAverage e Ω s r) 0 := by
    by_contra! hsmall
    exact hbad ((eventually_ge_atTop (n : ℝ)).mono fun r hr => hsmall r hr)
  choose R hR hfail using hx
  have ht : Tendsto R atTop atTop :=
    tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
  obtain ⟨φ,_,j,hj,M,hk,V,hv,hfit,c,happrox⟩ :=
    h e hloc Ω hΩ hb s hne he R ht (ε/2) (half_pos hε)
  have hinj : Set.InjOn (fun i : 𝓞 K => i - j) ↑s :=
    fun _ _ _ _ heq => sub_left_inj.mp heq
  have hzero := (PrimeRecord.exterior_limit s hs j hj (fun i => i-j) (sub_self j)
    hinj M hk V hv hfit).const_mul c
  rw [mul_zero] at hzero
  obtain ⟨n, hn, hsmall⟩ := (happrox.and
    (Metric.tendsto_nhds.mp hzero (ε/2) (half_pos hε))).exists
  rw [dist_zero_right] at hsmall
  have hbnd := norm_add_le ((evenAverage e Ω s (R (φ n)) : ℂ) - c * M.exterior s V n)
    (c * M.exterior s V n)
  rw [sub_add_cancel, Complex.norm_real] at hbnd
  have hn' := hfail (φ n)
  rw [dist_zero_right] at hn'
  exact (not_lt_of_ge hn') ((hbnd.trans_lt (add_lt_add_of_le_of_lt hn hsmall)).trans_eq
    (add_halves ε))

theorem both_of_fixed_and_records
    (hf : Hecke.Hypothesis K → ∀ e : Coordinates K, ∀ s : ℕ, 2 ≤ s → FixedSide e s)
    (hrec : RecordRealization K) : Theorem12 K ∧ Theorem11 K :=
  both_of_even_recovery (fun hK e => (shortBoxInput_iff_fixedSide e).mpr (hf hK e))
    (even_of_records hrec)

end SarnakK
