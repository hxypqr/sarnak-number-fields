module

public import SarnakK.CharBridgeRecDifference

/-! # Pairs of origins with common increments are one higher cube -/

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

variable {G : Type} [AddCommGroup G] {j : ℕ}

def origins (E : Finset G) (v : Fin j → G) : Finset G :=
  E.filter (fun x => ∀ s : Finset (Fin j), x + ∑ i ∈ s, v i ∈ E)

theorem mem_origins (E : Finset G) (v : Fin j → G) (x : G) :
    x ∈ origins E v ↔ ∀ s : Finset (Fin j), x + ∑ i ∈ s, v i ∈ E := by
  rw [origins,Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨by simpa using h ∅,h⟩⟩

theorem origins_nonempty (E : Finset G) (v : Fin j → G) :
    (origins E v).Nonempty ↔ Contains E v :=
  exists_congr fun x => mem_origins E v x

theorem origins_subset (E : Finset G) (v : Fin j → G) : origins E v ⊆ E :=
  Finset.filter_subset _ _

theorem origins_cons (E : Finset G) (d : G) (v : Fin j → G) :
    origins E (Fin.cons d v) = (origins E v).filter (fun x => x+d ∈ origins E v) := by
  ext x
  rw [Finset.mem_filter,mem_origins,mem_origins,mem_origins]
  constructor
  · intro h
    constructor
    · intro s
      simpa [Finset.sum_map] using h (s.map (Fin.succEmb _))
    intro s
    have hn : (0 : Fin (j+1)) ∉ s.map (Fin.succEmb _) := by simp
    simpa [Finset.sum_insert hn,Finset.sum_map,add_assoc] using h (insert 0 (s.map (Fin.succEmb _)))
  rintro ⟨h,h'⟩ s
  let u := Finset.univ.filter (fun i : Fin j => i.succ ∈ s)
  have he : u.map (Fin.succEmb _) = s.erase 0 := by
    ext i
    cases i using Fin.cases <;> simp [u]
  have hs : (∑ i ∈ s.erase 0, Fin.cons d v i) = ∑ i ∈ u, v i := by
    rw [← he,Finset.sum_map]
    simp
  by_cases hm : 0 ∈ s
  · rw [← Finset.add_sum_erase _ _ hm,hs,Fin.cons_zero,← add_assoc]
    exact h' u
  rw [Finset.erase_eq_of_notMem hm] at hs
  rw [hs]
  exact h u

def census (B E : Finset G) (j : ℕ) : ℝ :=
  ∑ y : Fin j → ↥B, ((origins E (fun i => (y i).val)).card:ℝ)

theorem census_zero (B E : Finset G) : census B E 0 = E.card := by
  have h (v : Fin 0 → G) : origins E v = E := by
    ext x
    rw [mem_origins]
    refine ⟨fun he => by simpa using he ∅,fun he s => ?_⟩
    have he' : s = ∅ := Subsingleton.elim _ _
    simpa [he'] using he
  simp [census,h]

theorem census_nonneg (B E : Finset G) (j : ℕ) : 0 ≤ census B E j :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem census_succ {B E : Finset G} (hd : ∀ x ∈ E, ∀ y ∈ E, y-x ∈ B) (j : ℕ) :
    census B E (j+1) =
      ∑ y : Fin j → ↥B, ((origins E (fun i => (y i).val)).card:ℝ)^2 := by
  rw [census,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => ↥B)),
    Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  let v := fun i => (y i).val
  have he (d : ↥B) :
      (fun i => ((Fin.consEquiv (fun _ : Fin (j+1) => ↥B)) (d,y) i).val) = Fin.cons d.val v := by
    funext i
    cases i using Fin.cases <;> simp [v]
  let S := origins E v
  have hS : S ⊆ E := origins_subset _ _
  have hc (x : G) (hx : x ∈ S) :
      (Finset.univ.filter fun d : ↥B => x+d.val ∈ S).card = S.card := by
    refine Finset.card_bij (fun d _ => x+d.val) (fun d hh => (Finset.mem_filter.mp hh).2)
      (fun d _ d' _ hh => Subtype.ext (add_left_cancel hh)) ?_
    intro z hz
    exact ⟨⟨z-x,hd x (hS hx) z (hS hz)⟩, by simp [hz],by simp⟩
  simp only [he,origins_cons,← Finset.sum_boole]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _x ∈ S, (S.card:ℝ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_boole,hc x hx]
    _ = _ := by simp [sq,S,v]

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport