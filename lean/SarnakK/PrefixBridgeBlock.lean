module

public import SarnakK.PrefixBridgeSuffix
public import SarnakK.PrefixBridgePrepared
public import SarnakK.LawEntropyBlock

/-!
# Prefix and suffix hypotheses for the arithmetic slot chain

The two intervals of slots jointly occupy the prescribed grid.
Their inverse quotas are bounded by the same uniform estimate.
Every slot is used with the nominal prime, its actual labels and
the common width bound of the mesh.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField Filter CellLaw Hecke Seed EntropyGrid EntropyScale
open scoped Classical BigOperators

def PrefixSparse (u δ : ℝ) : Prop :=
  ∀ {S : Type} [Fintype S] (σ : S → ℕ), Function.Injective σ →
    (∀ s, σ s < slotCount u) → ∑ s, (quota u (σ s))⁻¹ < δ

theorem prefix_sparse_tail {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, PrefixSparse u δ :=
  slot_scale_uniform δ h

def prefixTail (u : ℝ) := (depth u - early u) * width u

theorem prefix_slots {u : ℝ} (hu : 1 ≤ u) :
    early u * width u + prefixTail u = slotCount u := by
  unfold prefixTail
  rw [← add_mul,Nat.add_sub_of_le (early_le_depth hu)]
  rfl

theorem prefix_tail_count {u : ℝ} (hu : 1 ≤ u) (hl : 1 ≤ Real.log u) :
    5 ≤ prefixTail u := by
  have hh : (early u : ℝ) < (depth u : ℝ) := by
    unfold early depth
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hu),
      Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * Real.log u),Nat.le_ceil (100*u)]
  have hw : 5 ≤ width u := by
    have : (5:ℝ) ≤ (width u : ℝ) :=
      (show (5:ℝ) ≤ 5*Real.log u by linarith).trans (Nat.le_ceil _)
    exact_mod_cast this
  exact hw.trans (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (Nat.cast_lt.mp hh)))

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ} (B : Chain P G u)
    {a : 𝓞 K} {n : ℕ} {α γ : ℝ} (Q : Prepared a n α γ)
    {S : EntropySlots K} {δ : ℝ}

theorem EntropyGrid.Chain.prefix_sparse {i l : ℕ} (h : PrefixSparse u δ)
    (he : S = B.block i l) (hl : i + l ≤ slotCount u) :
    ∑ s, (S.v s)⁻¹ ≤ δ := by
  subst S
  exact (h (fun s : Fin l => i + s.val)
    (fun _ _ e => Fin.ext (Nat.add_left_cancel e))
    (fun s => (Nat.add_lt_add_left s.isLt i).trans_le hl)).le

theorem EntropyGrid.Chain.prefix_seeds (hL : 10 * slotCount u ≤ L)
    (hcap : (normCap K Q.D.m : ℝ) ≤ scale K (B.first/8))
    (he : S = B.block 0 (early u * width u)) : PrefixSeeds Q S := by
  subst S
  have h : early u * width u ≤ slotCount u :=
    (Nat.le_add_right _ _).trans (prefix_slots B.one).le
  exact ⟨B.block_pairwise _ _,B.block_prime _ _,
    fun i => Nat.cast_lt.mp (hcap.trans_lt (B.block_large _ _ i)),
    B.block_generated _ _,B.block_width _ _ ((Nat.mul_le_mul_left _ h).trans hL)⟩

theorem EntropyGrid.Chain.prefix_suffix {M : ℝ} (hL : 10 * slotCount u ≤ L)
    (he : S = B.block (early u * width u) (prefixTail u))
    (h : PrefixSparse u δ) (hδ : δ ≤ 1/12)
    (hm : ∀ b, S.penalty b ≤ M) :
    Nonempty (PrefixSuffix S (B.height (early u)) M) := by
  have hs := B.prefix_sparse h he (prefix_slots B.one).le
  subst S
  have hl : prefixTail u ≤ slotCount u :=
    (Nat.le_add_left _ _).trans (prefix_slots B.one).le
  have hc := prefix_tail_count B.one B.log
  obtain ⟨s,hx⟩ := B.block_dominant (early u * width u) (prefixTail u)
    ((by decide : 0 < 5).trans_le hc)
  refine ⟨⟨B.block_pairwise _ _,B.block_prime _ _,B.block_generated _ _,?_,
    B.height_cut _ _,hs.trans hδ,B.block_width _ _ ((Nat.mul_le_mul_left _ hl).trans hL),
    hm,s,hx⟩⟩
  exact hc.trans (Fintype.card_fin _).ge

end SarnakK.OrdinaryLaw
