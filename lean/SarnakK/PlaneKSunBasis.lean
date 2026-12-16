module

public import SarnakK.RealizeKPeriodicQuad

/-!
# Compression of a family of integer horizontal constraints
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
namespace Sun

variable {G : Type} [AddCommGroup G] [Fintype G] {k d n : ℕ}

theorem compress {I E : Type} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (L : I → E →ₗ[ℝ] ℝ) (p : I → Prop) {i₀ : I} (h₀ : p i₀)
    (hn : Module.finrank ℝ E ≤ n) :
    ∃ u : Fin n → I, (∀ j, p (u j)) ∧
      ∀ x, (∀ j, L (u j) x = 0) → ∀ i, p i → L i x = 0 := by
  let S := L '' {i | p i}
  let m := Module.finrank ℝ (Submodule.span ℝ S)
  have hm : m ≤ n :=
    (Submodule.finrank_le (Submodule.span ℝ S)).trans (by
      rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
      exact hn)
  obtain ⟨g,hg,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  choose a ha he using hg
  let u (j : Fin n) := if h : j.val < m then a ⟨j.val,h⟩ else i₀
  have hu (j : Fin m) : u (Fin.castLE hm j) = a j := by simp [u,j.isLt]
  refine ⟨u,fun j => ?_,fun x hx i hi => ?_⟩
  · unfold u
    split
    · exact ha _
    exact h₀
  have hmem : L i ∈ Submodule.span ℝ (Set.range g) := by
    rw [hspan]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  generalize L i = w at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    rw [← he j,← hu j]
    exact hx _
  | zero => rfl
  | add y z _ _ ih ik => rw [LinearMap.add_apply,ih,ik,add_zero]
  | smul a y _ ih => rw [LinearMap.smul_apply,ih,smul_zero]

abbrev Four (X : Type) := (X × X) × X × X
abbrev Row (d : ℕ) := Fin d → ℤ
abbrev Rows (d : ℕ) := Four (Row d)
abbrev Directions (d : ℕ) := Four (V d)

theorem dimension (d : ℕ) : Module.finrank ℝ (Directions d) = 4*d := by
  simp only [Directions,Four,V,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
  omega

def linearRow (a : Rows d) : Directions d →ₗ[ℝ] ℝ where
  toFun v := pairInt v.1.1 a.1.1 + pairInt v.1.2 a.1.2 +
    (pairInt v.2.1 a.2.1 + pairInt v.2.2 a.2.2)
  map_add' x y := by
    simp only [pairInt,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    simp only [pairInt,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      mul_assoc,← Finset.mul_sum,RingHom.id_apply]
    ring

end Sun
end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
