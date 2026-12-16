module

public import SarnakK.MarkWavePacking

/-!
# Two unweighted finite tests suffice

Both analytic inputs now involve only single waves, uniformly counted
progressions, and an explicit bound on the number of test functions.
One witness family may be used for both inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke
open scoped Classical

variable {D V : Type} [Fintype D] [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]
    {q : ∀ d, V → R d} {p : D → ℝ} {U : ∀ d r, Set (Slice q d r → ℂ)}
    {B W : Set (V → ℂ)} {t τ ρ a : ℝ}

def DetectRows (q : ∀ d, V → R d) (U : ∀ d r, Set (Slice q d r → ℂ))
    (W : Set (V → ℂ)) (t τ ρ a : ℝ) : Prop :=
  ∀ F, unit F → t/8 < a * density ρ (strong q U F (t/8)) →
    ∃ w ∈ W, unit w ∧ τ/2 * Fintype.card V ≤ score F w

def LiftRows (q : ∀ d, V → R d) (U : ∀ d r, Set (Slice q d r → ℂ))
    (B W : Set (V → ℂ)) (τ ρ a : ℝ) : Prop :=
  ∀ w : Fin (steps τ) → V → ℂ, (∀ i, w i ∈ W ∧ unit (w i)) →
    ∃ A : ∀ d, R d → Prop, a * density ρ A ≤ τ/8 ∧
      ∀ d r, ¬ A d r → ∀ f ∈ U d r, ∃ b ∈ insert 0 B,
        |score f (sliceWord q d r (∑ i, w i))| ≤
          fraction q d r * |score b (∑ i, w i)| + steps τ * (τ/8) * size q d r

theorem DetectRows.probe [Nonempty V] (h : DetectRows q U W t τ ρ a)
    (hd : Dominates q p ρ a) : Probe q p U W t τ :=
  fun F hF hm => h F hF (hd.many hm)

theorem LiftRows.lift (h : LiftRows q U B W τ ρ a)
    (hd : Dominates q p ρ a) : LiftTest q p U B W τ := by
  intro w hw
  obtain ⟨A,hA,hl⟩ := h w hw
  refine ⟨A,hd.few hA,?_⟩
  intro d r hr f hf
  obtain ⟨b,hb,he⟩ := hl d r hr f hf
  have hc : WaveCost B 1 b := by
    rcases Set.mem_insert_iff.mp hb with rfl|hm
    · exact .increase zero_le_one .zero
    · exact .atom hm
  rcases le_total 0 (score b (∑ i, w i)) with hp|hn
  · exact ⟨b,hc,by rwa [abs_of_nonneg hp] at he⟩
  refine ⟨(-1:ℝ) • b,by simpa using hc.scale (-1),?_⟩
  rw [score_scale,neg_one_mul,← abs_of_nonpos hn]
  exact he

variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k i N : ℕ} {P : Finset (𝓞 K)}

def RowTests (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k : ℕ)
    (P : Finset (𝓞 K)) [∀ d, Fintype (PrimeAlphabet P d)] (N : ℕ) (t ρ a : ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∃ W : Set (↥(cube e N) → ℂ),
    DetectRows (cubeClasses e P N) (cutRows e S k P N) W t τ ρ a ∧
    LiftRows (cubeClasses e P N) (cutRows e S k P N) (cutWords e S k N) W τ ρ a

theorem RowTests.cuts [hR : ∀ d, Fintype (PrimeAlphabet P d)] (hn : 0 < N)
    (h : RowTests e S k P N t ρ a)
    (hd : Dominates (cubeClasses e P N) (fun d => primeWeight P d.val) ρ a) :
    CutTests e S k P N t := by
  obtain ⟨τ,hτ,W,h₁,h₂⟩ := h
  have : Nonempty ↥(cube e N) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_cube]
    positivity)
  exact ⟨hR,τ,hτ,W,h₁.probe hd,h₂.lift hd⟩

end SarnakK.PrimeTransfer.MarkWave
