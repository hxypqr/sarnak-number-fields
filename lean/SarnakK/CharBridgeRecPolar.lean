module

public import SarnakK.HeckeBridgeJetRecurrence

/-! # The top difference of a diagonal multilinear polynomial -/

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

abbrev Tensor (G : Type) [AddCommGroup G] (j : ℕ) :=
  MultilinearMap ℤ (fun _ : Fin j => G) ℝ

def polarize (M : Tensor G j) : Tensor G j := ∑ σ : Equiv.Perm (Fin j), M.domDomCongr σ

theorem polarize_diag (M : Tensor G j) (x : G) :
    polarize M (fun _ => x) = j.factorial * M (fun _ => x) := by
  simp [polarize,MultilinearMap.domDomCongr_apply,Fintype.card_perm]

private theorem cancel (F : Finset (Fin j) → ℝ) (i : Fin j)
    (h : ∀ s, i ∉ s → F (insert i s) = F s) :
    (∑ s, (-1:ℝ)^s.card * F s) = 0 := by
  let u := (Finset.univ : Finset (Fin j)).erase i
  have hu : insert i u = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hn : i ∉ u := Finset.notMem_erase _ _
  rw [← Finset.powerset_univ,← hu,Finset.sum_powerset_insert hn,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hi : i ∉ s := fun h' => hn (Finset.mem_powerset.mp hs h')
  rw [h s hi,Finset.card_insert_of_notMem hi,pow_succ]
  ring

private def atom (x : G) (z : Fin j → G) (s : Finset (Fin j)) : Option (Fin j) → G
  | none => x
  | some i => if i ∈ s then z i else 0

private theorem expanded (M : Tensor G j) (x : G) (z : Fin j → G) (s : Finset (Fin j)) :
    M (fun _ => x + ∑ i ∈ s, z i) =
      ∑ r : Fin j → Option (Fin j), M (fun i => atom x z s (r i)) := by
  have he : (∑ a : Option (Fin j), atom x z s a) = x + ∑ i ∈ s, z i := by
    rw [Fintype.sum_option]
    simp only [atom,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [← he]
  exact M.map_sum (fun _ => atom x z s)

private def permChoice (σ : Equiv.Perm (Fin j)) : Fin j → Option (Fin j) :=
  fun i => some (σ i)

private theorem permChoice_injective :
    Function.Injective (permChoice (j := j)) :=
  fun _ _ h => Equiv.ext fun i => Option.some.inj (congrFun h i)

private theorem misses {r : Fin j → Option (Fin j)}
    (h : r ∉ Set.range permChoice) : ∃ a, ∀ k, r k ≠ some a := by
  by_contra! hn
  choose g hg using hn
  have hi : Function.Injective g := by
    intro a b he
    exact Option.some.inj ((hg a).symm.trans ((congrArg r he).trans (hg b)))
  let σ := Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩
  apply h
  refine ⟨σ.symm,?_⟩
  funext k
  have he : r (σ (σ.symm k)) = some (σ.symm k) := hg _
  rwa [σ.apply_symm_apply,eq_comm] at he

theorem polarization (M : Tensor G j) (x : G) (z : Fin j → G) :
    (-1:ℝ)^j * polarize M z =
      ∑ s : Finset (Fin j), (-1:ℝ)^s.card * M (fun _ => x + ∑ i ∈ s, z i) := by
  unfold polarize
  simp only [sum_apply, MultilinearMap.domDomCongr_apply, expanded M x z,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin j))))]
  refine Fintype.sum_of_injective permChoice permChoice_injective _ _ ?_ ?_
  · intro r hr
    obtain ⟨a,ha⟩ := misses hr
    refine cancel (fun s => M (fun i => atom x z s (r i))) a ?_
    intro s _
    apply congrArg M
    funext i
    cases h : r i with
    | none => rfl
    | some u =>
      have hu : u ≠ a := fun he => ha i (h.trans (congrArg some he))
      simp [atom,hu]
  intro σ
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ Finset.univ)]
  · simp [permChoice,atom]
  intro s _ hs
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  rw [M.map_coord_zero (σ.symm i) (by simp [atom,permChoice,hi]), mul_zero]

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport