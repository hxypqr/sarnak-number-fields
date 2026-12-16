module

public import SarnakK.MarkWaveNet
public import SarnakK.MarkWaveTerminal

/-!
# Test families on a fixed compact coordinate system

The period can vary with the test. The one common label uses all
periods up to u, and two coordinate meshes. Its size has a tower
bound whenever the dimension and the complexity do.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
variable {N u r : ℕ} {X : Type} {s : X → Fin r → ℝ}

def Allowed (e : Coordinates K) (N : ℕ) (s : X → Fin r → ℝ) (u : ℕ)
    (F : ↥(cube e N) → X → ℝ) : Prop :=
  (∀ v x, |F v x| ≤ 1) ∧ ∃ q : ℕ, 0 < q ∧ q ≤ u ∧ ∃ B : Fin u → LinearCut K,
    ∀ v w : ↥(cube e N), reduceMod K q v.val = reduceMod K q w.val →
    (∀ i, cutAt (B i) v.val ↔ cutAt (B i) w.val) → ∀ x y : X,
      |F v x - F w y| ≤ u * (‖pt e N v.val - pt e N w.val‖ + ‖s x-s y‖)

def resolution (u : ℕ) := 16 * u^2

def labelCost (d r u : ℕ) :=
  (u.factorial)^d * ((2 * resolution u + 1)^d * (2 * resolution u + 1)^r)

theorem label_tower (d : ℕ) {r u : ℕ → ℕ} (hr : TowerBound r) (hu : TowerBound u) :
    TowerBound (fun n => labelCost d (r n) (u n)) := by
  have hm : TowerBound (fun n => 2 * resolution (u n) + 1) :=
    ((TowerBound.const 2).mul ((TowerBound.const 16).mul (hu.pow 2))).add (TowerBound.const 1)
  exact ((factorial_bound hu).pow d).mul ((hm.pow d).mul (variable_power hm hr))

abbrev Labels (K : Type) [Field K] [NumberField K] (r u : ℕ) :=
  ModRing K u.factorial ×
    (Label (Module.finrank ℚ K) (resolution u) × Label r (resolution u))

theorem labels_card (K : Type) [Field K] [NumberField K] (r u : ℕ)
    [Fintype (ModRing K u.factorial)] :
    Fintype.card (Labels K r u) = labelCost (Module.finrank ℚ K) r u := by
  simp only [Labels,labelCost,Fintype.card_prod,card_modRing,Label,
    Fintype.card_fun,Fintype.card_fin]

theorem resolution_error (hu : 0 < u) :
    (u:ℝ) * ((resolution u:ℝ)⁻¹ + (resolution u:ℝ)⁻¹) ≤ (u:ℝ)⁻¹/8 := by
  unfold resolution
  push_cast
  field_simp
  linarith

theorem fixed_labels (e : Coordinates K) (hn : 0 < N) (hu : 0 < u)
    (hs : ∀ x, ‖s x‖ ≤ 1) :
    ∃ π : ↥(cube e N) → X → Labels K r u,
      ∀ {F}, Allowed e N s u F → ∃ B : Fin u → LinearCut K,
        ∀ v w x y, π v x = π w y →
        (∀ i, cutAt (B i) v.val ↔ cutAt (B i) w.val) →
        |F v x - F w y| ≤ (u:ℝ)⁻¹/8 := by
  have hm : 0 < resolution u := by unfold resolution; positivity
  obtain ⟨π,hπ⟩ := unit_labels hm (fun v : ↥(cube e N) => pt e N v.val) (unit_position e hn)
  obtain ⟨σ,hσ⟩ := unit_labels hm s hs
  refine ⟨fun v x => (reduceMod K u.factorial v.val,π v,σ x),?_⟩
  intro F hF
  obtain ⟨_,q,hq,hqu,B,hB⟩ := hF
  refine ⟨B,?_⟩
  intro v w x y he hb
  obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  exact (hB v w (label_period h₁ hq hqu) hb x y).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (hπ _ _ h₂) (hσ _ _ h₃))
      (Nat.cast_nonneg u)).trans (resolution_error hu))

theorem fixed_cells (e : Coordinates K) (hn : 0 < N) (hu : 0 < u)
    (hs : ∀ x, ‖s x‖ ≤ 1) (x : ↥(cube e N) → X) :
    ∃ π : ↥(cube e N) → Labels K r u,
      ∀ {F}, Allowed e N s u F → OnCells π u (fun v => F v (x v)) ((u:ℝ)⁻¹/8) := by
  obtain ⟨π,hπ⟩ := fixed_labels e hn hu hs
  refine ⟨fun v => π v (x v),?_⟩
  intro F hF
  obtain ⟨B,hB⟩ := hπ hF
  exact ⟨fun v => hF.1 _ _,B,fun v w => hB v w (x v) (x w)⟩

end SarnakK.PrimeTransfer.MarkWave
