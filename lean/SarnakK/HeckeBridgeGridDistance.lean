module

public import SarnakK.HeckeBridgeGridValues

/-!
# A coordinate path to the origin and the total cost of its steps
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open OrdinaryLaw Malcev
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {b p : 𝓞 K} {n h L : ℕ} {B R : ℝ} {f : 𝓞 K → ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K

def weight (e : Coordinates K) (t : 𝓞 K) := ∑ i, (e t i).toNat

def ClosedBox (e : Coordinates K) (L : ℕ) (t : 𝓞 K) :=
  ∀ j, 0 ≤ e t j ∧ e t j ≤ L

theorem ClosedBox.raw {t : 𝓞 K} (ht : ClosedBox e L t) : ‖rawTime e t‖ ≤ L := by
  apply (raw_centred e (Nat.cast_nonneg _) t).mp
  rw [mem_centredBox,Nat.floor_natCast]
  intro i
  obtain ⟨_,_⟩ := ht i
  omega

theorem ClosedBox.weight {t : 𝓞 K} (ht : ClosedBox e L t) :
    Interpolation.weight e t ≤ dK * L := by
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => L) ?_).trans_eq ?_
  · intro i _
    exact Int.toNat_le.mpr (ht i).2
  simp

theorem ClosedBox.previous {t : 𝓞 K} (ht : ClosedBox e L t) (hne : t ≠ 0) :
    ∃ i, ClosedBox e L (t-timeBasis e i) ∧
      Interpolation.weight e t = Interpolation.weight e (t-timeBasis e i) + 1 := by
  have hs : ∃ i, 0 < e t i := by
    by_contra! h
    exact hne (e.injective (by rw [map_zero]; exact funext fun i => le_antisymm (h _) (ht i).1))
  obtain ⟨i,hi⟩ := hs
  have ha (j : J) : e (t-timeBasis e i) j = e t j - ite (j=i) 1 0 := by
    rw [map_sub,Pi.sub_apply,timeBasis,e.apply_symm_apply,Pi.single_apply]
  refine ⟨i,fun j => ?_,?_⟩
  · rw [ha]
    obtain ⟨h,h'⟩ := ht j
    split
    · subst j
      omega
    omega
  unfold Interpolation.weight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (e (t-timeBasis e i) j).toNat) (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, (e (t-timeBasis e i) j).toNat) =
      ∑ j ∈ Finset.univ.erase i, (e t j).toNat := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [ha,ite_eq_right (Finset.mem_erase.mp hj).1,sub_zero]
  rw [he,ha,ite_eq_left rfl]
  omega

variable {G : Type} [PseudoMetricSpace G] {F : 𝓞 K → G}

theorem distance_origin (hb : 0 ≤ B)
    (h : ∀ t, ClosedBox e L t → ∀ i, dist (F (t+timeBasis e i)) (F t) ≤ B)
    {t : 𝓞 K} (ht : ClosedBox e L t) :
    dist (F t) (F 0) ≤ ((dK * L:ℕ):ℝ)*B := by
  suffices ∀ n : ℕ, ∀ x, ClosedBox e L x → weight e x ≤ n →
      dist (F x) (F 0) ≤ n*B from this _ _ ht ht.weight
  intro n
  induction n with
  | zero =>
    intro x hx hn
    by_cases he : x = 0
    · simp [he]
    obtain ⟨_,_,h⟩ := hx.previous he
    omega
  | succ n ih =>
    intro x hx hn
    by_cases he : x = 0
    · simp only [he,dist_self]
      positivity
    obtain ⟨i,hy,hw⟩ := hx.previous he
    have hh := h _ hy i
    rw [sub_add_cancel] at hh
    refine (dist_triangle _ (F (x-timeBasis e i)) _).trans
      ((add_le_add hh (ih _ hy (by omega))).trans_eq ?_)
    push_cast
    ring

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
