module

public import SarnakK.RealizeKLocal

/-!
# Coordinate lines of a derivative spectrum
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {d m : ℕ}
  {H A : Set (Fin (d+1) → G)} {ψ : (Fin (d+1) → G) → AddChar G ℂ}
  {f : G → ℂ} {δ α : ℝ}

section Lines

variable {X : Type} {U W : Set (Fin (d+1) → X)}

def line (U : Set (Fin (d+1) → X)) (j : Fin (d+1)) (b : Fin d → X) : Set X :=
  {t | insert j b t ∈ U}

theorem line_mono (h : U ⊆ W) (j : Fin (d+1)) (b : Fin d → X) :
    line U j b ⊆ line W j b := fun _ ht => h ht

theorem subset_of_lines (j : Fin (d+1)) (h : ∀ b, line U j b ⊆ line W j b) : U ⊆ W := by
  intro x
  obtain ⟨⟨t,b⟩,rfl⟩ := (Fin.insertNthEquiv (fun _ : Fin (d+1) => X) j).surjective x
  exact @h b t

def weave (j : Fin (d+1)) (B : (Fin d → X) → Set X) : Set (Fin (d+1) → X) :=
  let e := Fin.insertNthEquiv (fun _ : Fin (d+1) => X) j
  {x | (e.symm x).1 ∈ B (e.symm x).2}

theorem line_weave (j : Fin (d+1)) (B : (Fin d → X) → Set X) (b : Fin d → X) :
    line (weave j B) j b = B b := by
  ext t
  let e := Fin.insertNthEquiv (fun _ : Fin (d+1) => X) j
  change (e.symm (e (t,b))).1 ∈ B (e.symm (e (t,b))).2 ↔ t ∈ B b
  rw [e.symm_apply_apply]

variable [Fintype X]

theorem line_density (U : Set (Fin (d+1) → X)) (j : Fin (d+1)) :
    density U = 𝔼 b, density (line U j b) :=
  slice_average j (fun h => if h ∈ U then (1:ℝ) else 0)

theorem density_le_one' [Nonempty X] (U : Set X) : density U ≤ 1 := by
  refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  split <;> norm_num

theorem density_coe (B : Finset X) : density (↑B : Set X) = (B.card:ℝ)/Fintype.card X := by
  simp [density,Fintype.expect_eq_sum_div_card]

end Lines

omit [Fintype G] in
theorem FreimanOn.mono {X Y : Finset G} {χ : G → AddChar G ℂ}
    (h : FreimanOn χ m X) (hs : Y ⊆ X) : FreimanOn χ m Y := by
  have hi : m • frequencyGraph χ Y ⊆ m • frequencyGraph χ X :=
    Finset.nsmul_subset_nsmul_left (Finset.image_subset_image hs)
  exact fun _ ha _ hb he => h (hi ha) (hi hb) he

omit [Fintype G] in
theorem freiman_empty (χ : G → AddChar G ℂ) (hm : 0 < m) : FreimanOn χ m ∅ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp [FreimanOn,frequencyGraph,succ_nsmul]

def FreimanLines (ψ : (Fin (d+1) → G) → AddChar G ℂ) (m : ℕ)
    (A : Set (Fin (d+1) → G)) (j : Fin (d+1)) : Prop :=
  ∀ b, FreimanOn (ψ ∘ insert j b) m (line A j b).toFinset

theorem FreimanLines.mono {j : Fin (d+1)} (h : FreimanLines ψ m H j) (hs : A ⊆ H) :
    FreimanLines ψ m A j := by
  refine fun b => (h b).mono fun t ht => ?_
  exact Set.mem_toFinset.mpr (line_mono hs _ _ (Set.mem_toFinset.mp ht))

end SarnakK.Hecke.CoordinateInverse.Derivative
