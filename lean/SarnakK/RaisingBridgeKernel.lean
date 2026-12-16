module

public import SarnakK.RaisingBridgeSelection
public import SarnakK.RaisingBridgeExperiment

/-!
# Row kernel conditioned on its residue

Each residue gets a normalized conditional row. A zero-probability
residue uses a specified fallback row and reconstructs zero mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information
open scoped Classical

variable {X Y Z O : Type} [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype Y] in
theorem posterior_fst (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O)
    (x : X) (y : Y) :
    ∑ z, posterior p (fun t => (a t,b t)) o x (y,z) = posterior p a o x y := by
  unfold posterior
  rw [← Finset.sum_div,Finset.sum_comm]
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : o i = o x <;> by_cases h' : a i = y <;> simp [h,h']

omit [Fintype Z] in
theorem posterior_snd (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O)
    (x : X) (z : Z) :
    ∑ y, posterior p (fun t => (a t,b t)) o x (y,z) = posterior p b o x z := by
  unfold posterior
  rw [← Finset.sum_div,Finset.sum_comm]
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : o i = o x <;> by_cases h' : b i = z <;> simp [h,h']

def conditionalRow (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O)
    (z₀ : Z) (x : X) (y : Y) (z : Z) : ℝ :=
  if posterior p a o x y = 0 then (if z = z₀ then 1 else 0)
  else posterior p (fun t => (a t,b t)) o x (y,z) / posterior p a o x y

omit [Fintype Y] in
theorem conditionalRow_sum (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O)
    (z₀ : Z) (x : X) (y : Y) : ∑ z, conditionalRow p a b o z₀ x y z = 1 := by
  unfold conditionalRow
  by_cases h : posterior p a o x y = 0
  · simp [h]
  simp only [h, ite_false, ← Finset.sum_div, posterior_fst, div_self h]

theorem conditionalRow_nonneg (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O)
    (z₀ : Z) (hp : ∀ t, 0 < p t) (x : X) (y : Y) (z : Z) :
    0 ≤ conditionalRow p a b o z₀ x y z := by
  have hn := fun t => (hp t).le
  unfold conditionalRow
  split
  · split <;> norm_num
  exact div_nonneg ((posterior_law p _ o hn (hp x)).1 _) ((posterior_law p a o hn (hp x)).1 y)

theorem conditionalRow_joint (p : X → ℝ) (a : X → Y) (b : X → Z) (o : X → O)
    (z₀ : Z) (hp : ∀ t, 0 < p t) (x : X) (y : Y) (z : Z) :
    posterior p a o x y * conditionalRow p a b o z₀ x y z =
      posterior p (fun t => (a t,b t)) o x (y,z) := by
  unfold conditionalRow
  split
  · rename_i h
    rw [h, zero_mul]
    have h₀ := (posterior_law p (fun t => (a t,b t)) o (fun t => (hp t).le) (hp x)).1
    have h₁ := Finset.single_le_sum (f := fun z => posterior p (fun t => (a t,b t)) o x (y,z))
      (fun i _ => h₀ (y,i)) (Finset.mem_univ z)
    rw [posterior_fst,h] at h₁
    exact le_antisymm (h₀ _) h₁
  rename_i h
  exact mul_div_cancel₀ _ h

variable {D : Type} [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

abbrev ResidueIndex (X : Type) (R : D → Type) := X × (Σ d, R d)
abbrev LabelIndex (X : Type) (R L : D → Type) := X × (Σ d, R d × L d)
abbrev PairIndex (X : Type) (R L : D → Type) :=
  X × (Σ j, Σ d, (R d × L d) × (R j × L j))

def labelResidue (i : LabelIndex X R L) : ResidueIndex X R :=
  (i.1, ⟨i.2.1,i.2.2.1⟩)

def labelLeft (i : PairIndex X R L) : LabelIndex X R L :=
  (i.1, ⟨i.2.2.1,i.2.2.2.1⟩)

def labelRight (i : PairIndex X R L) : LabelIndex X R L :=
  (i.1, ⟨i.2.1,i.2.2.2.2⟩)

def rowKernel (p : X → ℝ) (b : ∀ d, X → R d) (a : ∀ d, X → L d)
    (o : X → O) (z₀ : ∀ d, L d) (i : LabelIndex X R L) : ℝ :=
  conditionalRow p (b i.2.1) (a i.2.1) o (z₀ i.2.1) i.1 i.2.2.1 i.2.2.2

theorem rowKernel_sum (p : X → ℝ) (b : ∀ d, X → R d) (a : ∀ d, X → L d)
    (o : X → O) (z₀ : ∀ d, L d) (i : ResidueIndex X R) :
    rowLoad labelResidue (rowKernel p b a o z₀) i = 1 := by
  obtain ⟨x,d,y⟩ := i
  unfold rowLoad
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_sigma, Finset.sum_eq_single d]
    · rw [Fintype.sum_prod_type]
      simp [labelResidue,rowKernel,conditionalRow_sum]
    · intro j _ hj
      exact Finset.sum_eq_zero fun t _ => ite_eq_right fun h =>
        hj (congrArg (fun v : ResidueIndex X R => v.2.1) h)
    · simp
  · intro t _ ht
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ht (congrArg Prod.fst h)
  · simp

end SarnakK.PrimeTransfer
