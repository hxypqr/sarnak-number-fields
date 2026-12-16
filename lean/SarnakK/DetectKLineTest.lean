module

public import SarnakK.DetectKLineSelect

/-! # A one-parameter horizontal-character obstruction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}

open Central
local notation "dK" => Module.finrank ℚ K
variable {N R W : ℕ} {U : Slice A}

def labels (U : Slice A) (B : ℕ) : Finset (X.I → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(B:ℤ)) (B:ℤ)).filter U.Character

theorem labels_mem : k ∈ labels U B ↔ Short.size B k ∧ U.Character k := by
  rw [labels,Finset.mem_filter,Fintype.mem_piFinset]
  apply and_congr_left
  intro _
  unfold Short.size
  simp only [Finset.mem_Icc]
  exact forall_congr' (fun i => by omega)

theorem labels_card (U : Slice A) (B : ℕ) (hr : Fintype.card X.I ≤ r) :
    (labels U B).card ≤ (2*B+1)^r := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Int.card_Icc]
  exact (Nat.pow_le_pow_left (by omega : _ ≤ 2*B+1) _).trans (Nat.pow_le_pow_right (by omega) hr)

def Path (X : PolynomialSpace e) (h : ℕ → X.G) :=
  ∀ i, ∃ P : Polynomial ℝ, P.natDegree ≤ X.degree i ∧
    ∀ n : ℕ, X.coord (h n) i = P.eval (n:ℝ)

theorem path_ray (hg : g ∈ X.paths) (x v : 𝓞 K) :
    Path X (fun n => g (x+n • v)) :=
  fun i => ((X.graded g).mp hg i).rays x v

def Obstruction (A : X.CentralData s M) (N W : ℕ) (k : X.I → ℤ) (h : ℕ → X.G) :=
  ∀ j, 0 < j → j ≤ s → Transport.Recurrence.Near (blend s j (fun n => χ A k (h n))) (W/(N:ℝ)^j)

def LineEstimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
    (∀ r, 0 < D r) ∧ ∀ r B N : ℕ, 11 ≤ B → B^D r ≤ N →
    ∀ {X : PolynomialSpace e} {M : ℕ} (A : X.CentralData s M), X.ExactGrid →
      Control A B → Fintype.card X.I ≤ r →
    ∀ U : Slice A, plane B U.V → (∀ t, A.Z.z t ∈ U.H) →
    ∀ h : ℕ → X.G, Path X h → (∀ n, h n ∈ U.H) →
    ∀ ψ m, Test A B ψ m → (B:ℝ)⁻¹ ≤ ‖𝔼 n : Fin N, ψ (h n.val)‖ →
    ∃ k : X.I → ℤ, Short.size (B^D r) k ∧ U.Character k ∧ Obstruction A N (B^D r) k h

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
