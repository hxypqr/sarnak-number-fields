module

public import SarnakK.MaskCode

/-!
# A deterministic dictionary before seeing a sampled sign word

A record fixes the active rows, the eligible sites, the surviving
divisors and all local decoding rules. For arbitrary binary input,
only the record and m labelled sites are needed to reproduce the
clipped estimator. This counts an entire dictionary, even when the
choice of mask depends on the input.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open scoped Classical

variable {K T : Type} [DecidableEq K] [Field K] {J V : Finset K} {θ : ℝ}

/-- Parameters known before the signs are sampled. The normalizer w
counts the original divisors and D contains the ones still in use. -/
structure Record (J V : Finset K) where
  active : Finset K
  eligible : Finset K
  sub : eligible ⊆ V
  D : K → Finset K
  w : K → ℝ
  ρ : K → ℝ
  a : K → K → (K → Bool) → ℝ
  queries : ∀ i ∈ active, ∀ d ∈ D i, sites J i d ⊆ eligible
  ne : ∀ i ∈ active, ∀ d ∈ D i, d ≠ 0
  bound : ∀ i ∈ active, ∀ d ∈ D i, ∀ f, |a i d f| ≤ 1
  depends : ∀ i ∈ active, ∀ d ∈ D i, ∀ f g : K → Bool,
    (∀ x ∈ sites J i d, f x = g x) → a i d f = a i d g
  denom : ∀ i ∈ active, (D i).card ≤ w i
  pos : ∀ i ∈ active, 0 ≤ ρ i

def Record.decode (r : Record J V) (θ : ℝ) {m : ℕ} (c : MaskCode V m) (i : K) : ℝ :=
  if i ∈ r.active then clip (estimate J (r.D i) i θ (fun d => r.a i d (recordedBits c))
    (r.w i) (recordedSites c)) else 0

theorem Record.decode_bound (r : Record J V) (θ : ℝ) {m : ℕ} (c : MaskCode V m) (i : K) :
    |r.decode θ c i| ≤ 1 := by
  unfold decode
  split
  · rw [abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · norm_num

def Record.loss (r : Record J V) (f : K → Bool) (v : K → ℝ) : ℝ :=
  ∑ i ∈ r.active, r.ρ i * (v i - truncated (r.D i) (fun d => r.a i d f) (r.w i)) ^ 2

theorem Record.exists_code (r : Record J V) (hJ : ∀ s ∈ J, s ≠ 0)
    (hθ : 0 < θ) (h1 : θ ≤ 1) {U S E : ℝ} (hU : 0 < U) (hs : 0 < S) (he : 0 < E)
    (hw : ∀ i ∈ r.active, U ≤ r.w i) (hsize : r.eligible.card * θ ≤ S)
    (hE : (∑ i ∈ r.active, r.ρ i) * ((J.card : ℝ) ^ 2 / (U * θ ^ J.card)) ≤ E)
    {m : ℕ} (hm : 2 * S ≤ m) (f : K → Bool) :
    ∃ c : MaskCode V m, r.loss f (r.decode θ c) ≤ 2 * E := by
  obtain ⟨M,hM,hcard,hcost⟩ := weighted_mask r.active r.D (fun i d => r.a i d f) r.w r.ρ
    hJ r.queries r.ne (fun i hi d hd => r.bound i hi d hd f) hθ h1 hU hs he r.denom hw
    r.pos hsize hE
  have hcard' : M.card ≤ m := by exact_mod_cast hcard.trans hm
  obtain ⟨c,hc,hf⟩ := encode_mask (hM.trans r.sub) hcard' f
  refine ⟨c, le_trans (le_of_eq ?_) hcost⟩
  unfold loss
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [decode,ite_eq_left hi,estimate_recorded J (r.D i) i θ (r.w i) (r.a i)
    (r.depends i hi) c f hc hf]

variable [Fintype T]

def dictionary (r : T → Record J V) (θ : ℝ) (m : ℕ) : Finset (K → ℝ) :=
  Finset.univ.image (fun z : T × MaskCode V m => (r z.1).decode θ z.2)

theorem dictionary_card (r : T → Record J V) (θ : ℝ) (m : ℕ) :
    (dictionary r θ m).card ≤ Fintype.card T * (V.card * 2 + 1) ^ m := by
  unfold dictionary
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_prod,card_maskCode]

theorem dictionary_bound (r : T → Record J V) (θ : ℝ) (m : ℕ) :
    ∀ v ∈ dictionary r θ m, ∀ i, |v i| ≤ 1 := by
  intro v hv
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
  exact (r z.1).decode_bound θ z.2

theorem dictionary_approximates (r : T → Record J V) (hJ : ∀ s ∈ J, s ≠ 0)
    (hθ : 0 < θ) (h1 : θ ≤ 1) {U S E : ℝ} (hU : 0 < U) (hs : 0 < S) (he : 0 < E)
    (hw : ∀ t, ∀ i ∈ (r t).active, U ≤ (r t).w i)
    (hsize : ∀ t, (r t).eligible.card * θ ≤ S)
    (hE : ∀ t, (∑ i ∈ (r t).active, (r t).ρ i) * ((J.card : ℝ) ^ 2 / (U * θ ^ J.card)) ≤ E)
    {m : ℕ} (hm : 2 * S ≤ m) (t : T) (f : K → Bool) :
    ∃ v ∈ dictionary r θ m, (r t).loss f v ≤ 2 * E := by
  obtain ⟨c,hc⟩ := (r t).exists_code hJ hθ h1 hU hs he (hw t) (hsize t) (hE t) hm f
  exact ⟨_, Finset.mem_image.mpr ⟨(t,c),Finset.mem_univ _,rfl⟩,hc⟩

end SarnakK.Sampling
