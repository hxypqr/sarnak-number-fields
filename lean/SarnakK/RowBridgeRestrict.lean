module

public import SarnakK.RowBridgeTableTests

/-!
# Tests on a full vector of residues with a fixed public part
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {B V I J : Type} [Fintype B] [Fintype V] [Fintype I] [DecidableEq I]
    {Z : I → Type} [∀ i, Fintype (Z i)]
variable (D : FrozenBook B V I J Z) (r : ∀ i, V → Z i) (U : V → (∀ i, Z i) → ℝ)
local notation "F" => {i // i ∉ D.keep}

def FrozenBook.restore (v : V) (u : ∀ i : F, Z i.val) (i : I) : Z i :=
  if h : i ∈ D.keep then r i v else u ⟨i,h⟩

def FrozenBook.restrict (v : V) (u : ∀ i : F, Z i.val) : ℝ :=
  U v (D.restore r v u)

variable (hd : ∀ v z y, (∀ i, i ∉ D.keep → (z i = r i v ↔ y i = r i v)) → U v z = U v y)

theorem FrozenBook.restore_hit (v : V) (u : ∀ i : F, Z i.val)
    (i : I) (hi : i ∉ D.keep) : D.restore r v u i = u ⟨i,hi⟩ :=
  dite_eq_right hi

include hd in
theorem FrozenBook.restrict_eq (v : V) (z : ∀ i, Z i) :
    D.restrict r U v (D.fresh z) = U v z := by
  refine hd v _ _ fun i hi => ?_
  rw [D.restore_hit r v _ i hi]
  rfl

include hd in
theorem FrozenBook.restrict_congr (v : V) (u y : ∀ i : F, Z i.val)
    (h : ∀ i : F, u i = r i.val v ↔ y i = r i.val v) :
    D.restrict r U v u = D.restrict r U v y := by
  refine hd v _ _ fun i hi => ?_
  rw [D.restore_hit r v _ i hi,D.restore_hit r v _ i hi]
  exact h ⟨i,hi⟩

variable [∀ i, Nonempty (Z i)]

include hd in
theorem FrozenBook.restrict_mean (v : V) (f : ℝ → ℝ) :
    (𝔼 u, f (D.restrict r U v u)) = 𝔼 z, f (U v z) := by
  rw [← fresh_mean D.keep (fun u => f (D.restrict r U v u))]
  exact Finset.expect_congr rfl fun z _ => congrArg f (D.restrict_eq r U hd v z)

variable [Nonempty B] [Fintype J] [Nonempty J] {b t M : ℝ} {H : ℕ}
    (hr : ∀ a z i, i ∉ D.keep → Function.Injective (fun x : ↥(D.supp a z) => r i x.val))
    (hH : ∀ a z, (D.supp a z).card ≤ H)
    (hU : ∀ v z, 0 ≤ U v z) (hm : ∀ v, (𝔼 z, U v z) = 1)
    (hb₀ : 0 ≤ b) (ht : 0 < t) (hs : t * (4*b) ≤ 1/2)

include hd hr hH hU hm hb₀ ht hs in
theorem FrozenBook.lower_bounded
    (hM : ∀ v z, U v z ≤ M)
    (hb : ∀ a z v, D.w a z v / Fintype.card V * M ≤ b) :
    ∃ g : B → (∀ i, Z i) → ℝ,
      (𝔼 a, 𝔼 z, g a z) ≤ flagBudget (fun i : F => Z i.val) (Fintype.card (J × J)) H b t 1 ∧
      ∀ a z j k, loss (D.w a z) (D.word a z j) (D.word a z k) ≤
        loss (fun v => D.w a z v * U v z) (D.word a z j) (D.word a z k) + g a z := by
  obtain ⟨g,hg,hpair⟩ := D.bounded r (D.restrict r U) hr hH (fun v _ => hU v _)
    (fun v => (D.restrict_mean r U hd v id).trans (hm v)) (D.restrict_congr r U hd)
    hb₀ (fun a z v _ => (mul_le_mul_of_nonneg_left (hM v.val _)
      (div_nonneg (D.nonneg a z v.val) (Nat.cast_nonneg _))).trans (hb a z v.val)) ht hs
  refine ⟨g,hg,fun a z j k => ?_⟩
  have hh := (abs_le.mp (hpair a z j k)).1
  simp only [gap,D.restrict_eq r U hd] at hh
  exact neg_le_sub_iff_le_add.mp hh

include hd hr hH hU hm hb₀ ht hs in
theorem FrozenBook.lower_clipped
    {θ : ℝ} (hM : 0 < M) (hθ : 0 ≤ θ)
    (h₂ : ∀ v, (𝔼 z, (U v z)^2) ≤ θ * M)
    (hb : ∀ a z v, D.w a z v / Fintype.card V * M ≤ b) :
    ∃ g : B → (∀ i, Z i) → ℝ,
      (𝔼 a, 𝔼 z, g a z) ≤
        flagBudget (fun i : F => Z i.val) (Fintype.card (J × J)) H b t 1 + 4*θ ∧
      ∀ a z j k, loss (D.w a z) (D.word a z j) (D.word a z k) ≤
        loss (fun v => D.w a z v * U v z) (D.word a z j) (D.word a z k) + g a z := by
  obtain ⟨g,hg,hpair⟩ := D.clipped r (D.restrict r U) hr hH (fun v _ => hU v _)
    (fun v => (D.restrict_mean r U hd v id).trans (hm v)) (D.restrict_congr r U hd)
    hM hθ (fun v => (D.restrict_mean r U hd v (fun x => x^2)).trans_le (h₂ v))
    hb₀ (fun a z v => hb a z v.val) ht hs
  refine ⟨g,hg,fun a z j k => ?_⟩
  have hh := hpair a z j k
  simp only [gap,D.restrict_eq r U hd,neg_sub] at hh
  exact sub_le_iff_le_add'.mp hh

end SarnakK.RecordFit
