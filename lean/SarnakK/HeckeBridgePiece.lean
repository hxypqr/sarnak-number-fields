module

public import SarnakK.DyadicGain
public import SarnakK.RaisingBridgeDictionary
public import SarnakK.CompactNet

/-!
# Codes for a clipped and translated initial wave

On a nonzero block, one position in the block and one position in the
source cube determine the whole translation. This finite choice also
specifies the cutoff, even when only one position survives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Metric
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

def pieceWave (e : Coordinates K) (H h : ℕ) (a : ↥(cube e H)) (b : ↥(cube e h))
    (c : ℂ) (w : Test) (t : ↥(cube e h)) : ℂ :=
  let x := a.val - b.val + t.val
  if x ∈ cube e H then c * w x else 0

def pieceWords (e : Coordinates K) (S : Set Test) (H h : ℕ) :
    Set (↥(cube e h) → ℂ) :=
  {u | ∃ (a : ↥(cube e H)) (b : ↥(cube e h)) (c : ℂ) (w : AdmissibleTests S),
    ‖c‖ = 1 ∧ u = pieceWave e H h a b c w.val}

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {H h : ℕ}

theorem pieceWords_unit : ∀ f ∈ pieceWords e S H h, ∀ v, ‖f v‖ ≤ 1 := by
  rintro _ ⟨a,b,c,w,hc,rfl⟩ v
  unfold pieceWave
  dsimp only
  split
  · rw [norm_mul,hc,one_mul]
    exact w.property.2 _
  simp

theorem pieceWords_neg : ∀ f ∈ pieceWords e S H h, -f ∈ pieceWords e S H h := by
  rintro _ ⟨a,b,c,w,hc,rfl⟩
  refine ⟨a,b,-c,w,(norm_neg _).trans hc,?_⟩
  funext t
  simp [pieceWave]
  split <;> simp

theorem local_piece {F : Test} (hF : LocalPieces e S H F) (hh : h ≤ H) (z : 𝓞 K) :
    SignedAtom (pieceWords e S H h) (fun t : ↥(cube e h) => F (z+t.val)) := by
  by_cases h₀ : ∀ t ∈ cube e h, F (z+t) = 0
  · exact Or.inl (funext fun t => h₀ t.val t.property)
  obtain ⟨y,c,w,hc,hw⟩ := (hF h hh z).resolve_left h₀
  push Not at h₀
  obtain ⟨b,hb,hne⟩ := h₀
  have ha : z+b-y ∈ cube e H := by
    by_contra ha
    exact hne ((hw b hb).trans (ite_eq_right ha))
  refine Or.inr (Or.inl ⟨⟨_,ha⟩,⟨b,hb⟩,c,w,hc,?_⟩)
  funext t
  rw [hw t.val t.property]
  unfold pieceWave
  dsimp only
  rw [show z+b-y-b+t.val = z+t.val-y by abel]

theorem piece_close {a : ↥(cube e H)} {b : ↥(cube e h)}
    {c c' : ℂ} {w w' : AdmissibleTests S} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ‖c‖ = 1) (hd : ‖c-c'‖ ≤ δ)
    (hw : ∀ x ∈ cube e H, ‖w.val x-w'.val x‖ ≤ δ) (v : ↥(cube e h)) :
    ‖pieceWave e H h a b c w.val v - pieceWave e H h a b c' w'.val v‖ ≤ 2*δ := by
  let x := a.val - b.val + v.val
  by_cases hx : x ∈ cube e H
  · change ‖(if x ∈ cube e H then c*w.val x else 0) -
      (if x ∈ cube e H then c'*w'.val x else 0)‖ ≤ _
    rw [ite_eq_left hx,ite_eq_left hx,show c*w.val x - c'*w'.val x =
      c*(w.val x - w'.val x) + (c-c')*w'.val x by ring,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,hc,one_mul]
      exact hw _ hx
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (w'.property.2 _)).trans hd
  unfold x at hx
  simpa [pieceWave,hx] using (show 0 ≤ 2*δ by positivity)

theorem phase_codes :
    ∀ᶠ h : ℕ in atTop, ∃ T : Finset ℂ,
      (∀ z ∈ T, ‖z‖ = 1) ∧ T.card ≤ h^3 ∧
      ∀ c : ℂ, ‖c‖ = 1 → ∃ z ∈ T, ‖c-z‖ ≤ (h : ℝ)⁻¹ := by
  obtain ⟨C,hC,h⟩ := Hecke.compact_net (isCompact_sphere (0:ℂ) 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    eventually_ge_atTop (1 : ℕ)] with k hk hk'
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk'
  have hp := zero_lt_one.trans_le hk₁
  obtain ⟨T,hsub,hcard,hcov⟩ := h _ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hk₁)
  refine ⟨T,fun z hz => ?_,?_,fun c hc => ?_⟩
  · simpa only [mem_sphere,dist_zero_right] using hsub hz
  · rw [inv_inv,Complex.finrank_real_complex] at hcard
    have hm := hcard.trans (mul_le_mul_of_nonneg_right hk (by positivity))
    rw [← pow_succ'] at hm
    exact_mod_cast hm
  obtain ⟨z,hz,he⟩ := hcov c (by simpa only [mem_sphere,dist_zero_right] using hc)
  rw [dist_eq_norm] at he
  exact ⟨z,hz,he⟩

end SarnakK.PrimeTransfer
