module

public import SarnakK.TowerThreshold

/-!
# Simultaneous thresholds for varying finite collections
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators


/-- One can select the index with the largest least threshold separately
at each stage. This uses no quantitative dependence on the number of
indices and does not replace the bound by a pointwise eventuality. -/
theorem TowerEventually.simultaneous {α : ℕ → Type} [∀ m, Fintype (α m)]
    [∀ m, Nonempty (α m)] {P : ∀ m, α m → ℕ → Prop}
    (h : ∀ f : ∀ m, α m, TowerEventually (fun m i => P m (f m) i)) :
    TowerEventually (fun m i => ∀ a, P m a i) := by
  have hex (m : ℕ) (a : α m) : ∃ n, ∀ i ≥ n, P m a i := by
    let g : ∀ m, α m := fun j => Classical.choice inferInstance
    let f := Function.update g m a
    obtain ⟨T,_,ht⟩ := h f
    refine ⟨T m,?_⟩
    simpa only [f,Function.update_self] using ht m
  let t (m : ℕ) (a : α m) := Nat.find (hex m a)
  have hm (m) : ∃ a : α m, ∀ b : α m, t m b ≤ t m a := by
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (t m) Finset.univ_nonempty
    exact ⟨a,fun b => ha b (Finset.mem_univ b)⟩
  choose f hf using hm
  obtain ⟨T,hT,ht⟩ := h f
  refine ⟨T,hT,?_⟩
  intro m i hi a
  have hh : t m (f m) ≤ T m := Nat.find_min' (hex m (f m)) (ht m)
  exact Nat.find_spec (hex m a) i ((hf m a).trans (hh.trans hi))

theorem TowerEventually.below {N : ℕ → ℕ} {P : ℕ → ℕ → ℕ → Prop}
    (h : ∀ f : ℕ → ℕ, (∀ m, f m ≤ N m) → TowerEventually (fun m i => P m (f m) i)) :
    TowerEventually (fun m i => ∀ n ≤ N m, P m n i) := by
  have hh : TowerEventually (fun m i => ∀ n : Fin (N m+1), P m n i) :=
    TowerEventually.simultaneous (α := fun m => Fin (N m+1))
      (P := fun m n i => P m n i) fun f =>
        h (fun m => f m) (fun m => Nat.le_of_lt_succ (f m).isLt)
  exact hh.mono fun m i hi n hn => hi ⟨n,Nat.lt_succ_of_le hn⟩

end SarnakK.Hecke
