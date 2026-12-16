module

public import SarnakK.HeckeBridgeJetRecurrence

/-! # Dense fibres of a finite product -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {G : Type} {B : Finset G} {j T : ℕ}

/-- Density at least 1/T under counting measure on the j-fold product. -/
def Many (B : Finset G) (j T : ℕ) (p : (Fin j → G) → Prop) : Prop :=
  B.card^j ≤ T * (Finset.univ.filter fun y : Fin j → ↥B => p (fun i => (y i).val)).card

theorem Many.mono {p q : (Fin j → G) → Prop} (h : Many B j T p)
    (hp : ∀ x, p x → q x) : Many B j T q := by
  exact le_trans h (Nat.mul_le_mul_left _ (Finset.card_le_card
    (Finset.monotone_filter_right _ (fun _ _ hx => hp _ hx))))

theorem Many.zero {p : (Fin 0 → G) → Prop} (h : Many B 0 T p) (x : Fin 0 → G) :
    p x := by
  have hn := Nat.pos_of_mul_pos_left ((by simp : 0 < B.card^0).trans_le h)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hn
  rw [Subsingleton.elim x (fun i => (y i).val)]
  exact (Finset.mem_filter.mp hy).2

def fibre (B : Finset G) (p : (Fin (j+1) → G) → Prop) (z : Fin j → G) : Finset G :=
  B.filter (fun x => p (Fin.cons x z))

theorem fibre_count (B : Finset G) (p : (Fin (j+1) → G) → Prop) :
    (Finset.univ.filter fun y : Fin (j+1) → ↥B => p (fun i => (y i).val)).card =
      ∑ y : Fin j → ↥B, (fibre B p (fun i => (y i).val)).card := by
  rw [Finset.card_filter, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => ↥B)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold fibre
  rw [Finset.card_filter, ← Finset.sum_attach B]
  refine Finset.sum_congr (by simp) fun x _ => ?_
  have he : (fun i => ((Fin.consEquiv (fun _ : Fin (j+1) => ↥B)) (x,y) i).val) =
      Fin.cons x.val (fun i => (y i).val) := by
    funext i
    cases i using Fin.cases <;> simp
  simp only [he]

theorem Many.fibres {p : (Fin (j+1) → G) → Prop} (hb : B.Nonempty)
    (h : Many B (j+1) T p) :
    Many B j (2*T) (fun z => B.card ≤ (2*T) * (fibre B p z).card) := by
  unfold Many at h ⊢
  rw [fibre_count] at h
  let n (y : Fin j → ↥B) := (fibre B p (fun i => (y i).val)).card
  let q (y : Fin j → ↥B) := B.card ≤ 2*T * n y
  let _ : DecidablePred q := fun y => Classical.propDecidable (q y)
  have hi (y : Fin j → ↥B) : 2*T * n y ≤ B.card +
      B.card * (2*T * (if q y then 1 else 0)) := by
    by_cases hy : q y
    · rw [ite_eq_left hy,mul_one,mul_comm B.card]
      exact (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)).trans (by omega)
    · rw [ite_eq_right hy,mul_zero,mul_zero,add_zero]
      exact le_of_not_ge hy
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hi y)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_boole,mul_assoc 2] at hh
  have he : 2*(B.card^j * B.card) ≤ 2*(T * ∑ y, n y) :=
    Nat.mul_le_mul_left 2 (by rw [← pow_succ]; exact h)
  change B.card^j ≤ 2*T * (Finset.univ.filter q).card
  apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr hb)
  rw [mul_comm B.card (B.card^j)]
  have hx := he.trans hh
  rw [two_mul] at hx
  refine (Nat.le_of_add_le_add_left hx).trans_eq ?_
  congr 3

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport