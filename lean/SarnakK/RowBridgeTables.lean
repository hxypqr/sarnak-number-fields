module

public import SarnakK.RowBridgePenalty
public import SarnakK.RowBridgeFreeze
public import SarnakK.RowBridgeBudget

/-!
# Row dictionaries depending on a starting residue
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators


variable {B V I J : Type} [Fintype B] [Fintype V] [Fintype I] [DecidableEq I]
    {Z : I → Type} [∀ i, Fintype (Z i)]

/-- Public data are indexed by B. Among the remaining coordinates, only
those in keep may determine the row weights and the dictionary. The
support bound may use an arbitrary superset of the active row. -/
structure FrozenBook (B V I J : Type) (Z : I → Type) [Fintype B] [Fintype V]
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Z i)] where
  keep : Finset I
  supp : B → (∀ i, Z i) → Finset V
  w : B → (∀ i, Z i) → V → ℝ
  word : B → (∀ i, Z i) → J → V → ℝ
  nonneg : ∀ a z v, 0 ≤ w a z v
  outside : ∀ a z v, v ∉ supp a z → w a z v = 0
  unit : ∀ a z j v, |word a z j v| ≤ 1
  weight_fixed : ∀ a z u, w a (freeze keep z u) = w a z
  words_fixed : ∀ a z u, word a (freeze keep z u) = word a z
  mass : (𝔼 a, 𝔼 z, 𝔼 v, w a z v) ≤ 1

variable [Nonempty B] [Fintype J] [Nonempty J] [∀ i, Nonempty (Z i)]
    (D : FrozenBook B V I J Z)
    (r : ∀ i, V → Z i) {b t : ℝ} {H : ℕ}
local notation "F" => {i // i ∉ D.keep}

def FrozenBook.gap (a : B) (z : (∀ i, Z i)) (u : V → ℝ) (j k : J) : ℝ :=
  loss (fun v => D.w a z v * u v) (D.word a z j) (D.word a z k) -
    loss (D.w a z) (D.word a z j) (D.word a z k)

def FrozenBook.fresh (z : (∀ i, Z i)) (i : F) : Z i.val := z i.val

omit [Nonempty B] [Fintype J] [Nonempty J] [∀ i, Nonempty (Z i)] in
theorem FrozenBook.fresh_reset (z u : (∀ i, Z i)) :
    D.fresh (freeze D.keep z u) = D.fresh u :=
  funext fun i => freeze_fresh _ _ _ i.property

set_option maxHeartbeats 1000000 in
theorem FrozenBook.bounded
    (U : V → (∀ i : F, Z i.val) → ℝ)
    (hr : ∀ a z i, i ∉ D.keep → Function.Injective (fun x : ↥(D.supp a z) => r i x.val))
    (hH : ∀ a z, (D.supp a z).card ≤ H)
    (hU : ∀ v u, 0 ≤ U v u) (hm : ∀ v, (𝔼 u, U v u) = 1)
    (hd : ∀ v u y, (∀ i : F, u i = r i.val v ↔ y i = r i.val v) → U v u = U v y)
    (hb₀ : 0 ≤ b) (hb : ∀ a z, ∀ v : ↥(D.supp a z), ∀ u,
      rowWeight (D.supp a z) (D.w a z) v * U v.val u ≤ b)
    (ht : 0 < t) (hs : t * (4*b) ≤ 1/2) :
    ∃ g : B → (∀ i, Z i) → ℝ,
      (𝔼 a, 𝔼 z, g a z) ≤ flagBudget (fun i : F => Z i.val) (Fintype.card (J × J)) H b t 1 ∧
      ∀ a z j k, |D.gap a z (fun v => U v (D.fresh z)) j k| ≤ g a z := by
  let P (a : B) (z : (∀ i, Z i)) (q : J × J) := |D.gap a z (fun v => U v (D.fresh z)) q.1 q.2|
  let C (a : B) (z : (∀ i, Z i)) := flagBudget (fun i : F => Z i.val) (Fintype.card (J × J))
    (D.supp a z).card b t (𝔼 v, D.w a z v)
  have he (a : B) (z : (∀ i, Z i)) : ∃ g : (∀ i : F, Z i.val) → ℝ, (𝔼 u, g u) ≤ C a z ∧
      ∀ u q, P a (freeze D.keep z u) q ≤ g (D.fresh u) := by
    obtain ⟨g,hg,hpair⟩ := bounded_comparison (D.supp a z) (fun i : F => r i.val) (D.w a z)
      U (D.word a z) (D.nonneg a z) (D.outside a z) (D.unit a z)
      (fun i => hr a z _ i.property) (fun v _ => hU v) hb₀
      (fun v _ => hm v) (fun v _ => hd v) ht hs (hb a z)
    refine ⟨g,hg,fun u q => ?_⟩
    simp only [P,gap,D.weight_fixed,D.words_fixed,D.fresh_reset]
    exact hpair _ _ _
  obtain ⟨g,hg,hpair⟩ := frozen_fresh_envelope D.keep P C he
  refine ⟨g,hg.trans ?_,fun a z j k => hpair a z (j,k)⟩
  simpa only [mul_zero,zero_mul,add_zero] using
    flagBudget_average (fun i : F => Z i.val) (Fintype.card (J × J)) hb₀ ht
      (le_refl 0) (fun a z => 𝔼 v, D.w a z v) D.mass hH

end SarnakK.RecordFit
