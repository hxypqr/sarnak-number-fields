module

public import SarnakK.MarkWaveWitness
public import SarnakK.RowSignHeight

/-!
# Compact coordinates for a tuple of test trajectories

The observable of a tuple is its mean. Its Lipschitz constant is
bounded by the largest individual bound, independently of the
number of factors. The coordinate count grows linearly.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {T : Finset Letter} {n N r u : ℕ} {X : Type} {f : X → ℂ}

def Controlled (f : X → ℂ) (r u : ℕ) : Prop :=
  ∃ s : X → Space r, (∀ x, ‖s x‖ ≤ 1) ∧ ∀ x y, ‖f x - f y‖ ≤ u * ‖s x - s y‖

theorem pad_coordinates {I : Type} [Fintype I] (hr : Fintype.card I ≤ r)
    (s : X → I → ℝ) (hs : ∀ x, ‖s x‖ ≤ 1) :
    ∃ t : X → Space r, (∀ x, ‖t x‖ ≤ 1) ∧ ∀ x y, ‖s x - s y‖ ≤ ‖t x - t y‖ := by
  let E := Fintype.equivFin I
  let t : X → Space r := fun x j =>
    if h : j.val < Fintype.card I then s x (E.symm ⟨j.val,h⟩) else 0
  refine ⟨t,?_,?_⟩
  · intro x
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    dsimp [t]
    split
    · exact (norm_le_pi_norm (s x) _).trans (hs x)
    simp
  intro x y
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := norm_le_pi_norm (t x - t y) (Fin.castLE hr (E i))
  simpa [t,(E i).isLt] using h

theorem Controlled.of_coordinates {I : Type} [Fintype I] (hr : Fintype.card I ≤ r)
    (s : X → I → ℝ) (hs : ∀ x, ‖s x‖ ≤ 1)
    (hf : ∀ x y, ‖f x - f y‖ ≤ u * ‖s x - s y‖) : Controlled f r u := by
  obtain ⟨t,ht,hd⟩ := pad_coordinates hr s hs
  exact ⟨t,ht,fun x y => (hf x y).trans
    (mul_le_mul_of_nonneg_left (hd x y) (Nat.cast_nonneg _))⟩

theorem Fibre.family_control (h : ∀ b ∈ T, SmallLetter b u) (i : Option ↥T) :
    Controlled (family e T i).read u u := by
  cases i with
  | none =>
    refine ⟨fun _ => 0,fun _ => by simp,fun _ _ => ?_⟩
    simp [family,constant]
  | some i =>
    have hb := h i.val i.property
    choose s hs he using i.val.data.chart.reduce
    apply Controlled.of_coordinates ((Fintype.card_fin _).le.trans hb.dim) s hs
    intro x y
    change ‖i.val.F x - i.val.F y‖ ≤ _
    rw [← he x i.val.obs,← he y i.val.obs]
    exact hb.modulus _ _ (hs x) (hs y)

theorem Witness.control (h : ∀ b ∈ T, SmallLetter b u) (a : Witness e T) :
    Controlled a.read u u := by
  obtain ⟨s,hs,hf⟩ := Fibre.family_control (e := e) h a.tag
  refine ⟨s,hs,fun x y => ?_⟩
  rw [read,read,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) a.bounded).trans (hf x y)

theorem Witness.track_control (h : ∀ b ∈ T, SmallLetter b u)
    (a : Fin n → Witness e T) (hn : 0 < n) (N : ℕ) :
    Controlled (track a hn N).read (n*u) u := by
  choose s hs hf using fun i => (a i).control h
  let t : (∀ i, (a i).X) → Fin n × Fin u → ℝ := fun z j => s j.1 (z j.1) j.2
  apply Controlled.of_coordinates (by simp : Fintype.card (Fin n × Fin u) ≤ n*u) t
  · intro x
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    exact (norm_le_pi_norm (s j.1 (x j.1)) j.2).trans (hs _ _)
  intro x y
  change ‖(n:ℝ)⁻¹ • (∑ i, (a i).read (x i)) -
    (n:ℝ)⁻¹ • (∑ i, (a i).read (y i))‖ ≤ _
  rw [← smul_sub,← Finset.sum_sub_distrib]
  apply mean_bound hn
  intro i
  refine (hf i _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  exact fun j => norm_le_pi_norm (t x - t y) (i,j)

end SarnakK.PrimeTransfer.MarkWave
