module

public import SarnakK.RaisingBridgeApproximation

/-!
# Lifting a real word slice by slice without changing its wave cost
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open PrimeTransfer
open scoped Classical BigOperators

variable {V D : Type}

def realWord (V : Type) : (V → ℂ) →ₗ[ℝ] (V → ℂ) where
  toFun f x := ((f x).re : ℂ)
  map_add' f g := by
    funext x
    simp
  map_smul' r f := by
    funext x
    simp [Complex.real_smul]

theorem realWord_distance (f g : V → ℂ) (x : V) :
    ‖realWord V f x - realWord V g x‖ ≤ ‖f x - g x‖ := by
  change ‖((f x).re : ℂ) - ((g x).re : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem wave_lift_real {A B : Set (V → ℂ)} {c : ℝ} {g : V → ℂ}
    (hl : ∀ f ∈ B, ∃ x ∈ A, realWord V x = f)
    (h : WaveCost B c g) : ∃ x, WaveCost A c x ∧ realWord V x = g := by
  induction h with
  | zero => exact ⟨0,.zero,map_zero _⟩
  | atom hg =>
    obtain ⟨x,hx,he⟩ := hl _ hg
    exact ⟨x,.atom hx,he⟩
  | scale r _ ih =>
    obtain ⟨x,hx,he⟩ := ih
    exact ⟨r • x,hx.scale r,by rw [map_smul,he]⟩
  | sub _ _ ih ij =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨y,hy,hf⟩ := ij
    exact ⟨x-y,hx.sub hy,by rw [map_sub,he,hf]⟩
  | increase ht _ ih =>
    obtain ⟨x,hx,he⟩ := ih
    exact ⟨x,hx.increase ht,he⟩

variable {R : D → Type} {q : ∀ d, V → R d} {w : D → ℝ}
    {U W : ∀ d r, Set (Slice q d r → ℂ)}
    {A B : Set (V → ℂ)} {t : ℝ}

theorem lift_slices (hl : ∀ d r, ∀ f ∈ W d r, ∃ x ∈ U d r,
      realWord (Slice q d r) x = f)
    (f : D → V → ℂ) (hf : ∀ d r, WaveCost (W d r) 1 (sliceWord q d r (f d))) :
    ∃ g : D → V → ℂ, (∀ d r, WaveCost (U d r) 1 (sliceWord q d r (g d))) ∧
      ∀ d, realWord V (g d) = f d := by
  choose z hz he using fun d r => wave_lift_real (hl d r) (hf d r)
  let g := fun d v => z d (q d v) ⟨v,rfl⟩
  have hg (d) (r : R d) : sliceWord q d r (g d) = z d r := by
    funext v
    obtain ⟨v,hv⟩ := v
    subst r
    rfl
  exact ⟨g,fun d r => by rw [hg]; exact hz d r,
    fun d => funext fun v => congrFun (he d (q d v)) ⟨v,rfl⟩⟩

theorem directional_real [Fintype D] [Fintype V]
    (h : DirectionalApproximation q w U A t)
    (hl : ∀ d r, ∀ f ∈ W d r, ∃ x ∈ U d r, realWord (Slice q d r) x = f)
    (hu : ∀ f ∈ A, realWord V f ∈ B) :
    DirectionalApproximation q w W B t := by
  intro f hf
  obtain ⟨g,hg,he⟩ := lift_slices hl f hf
  obtain ⟨a,ha,herr⟩ := h g hg
  refine ⟨realWord V a,?_,?_⟩
  · simpa using ha.map (realWord V) zero_le_one (fun x hx => WaveCost.atom (hu x hx))
  have hsum : realWord V (∑ d, w d • g d) = ∑ d, w d • f d := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [map_smul,he]
  rw [← hsum]
  exact le_trans (Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _)
    (realWord_distance _ _ _) 2) herr

end SarnakK.WeightedDescent.Harmonic
