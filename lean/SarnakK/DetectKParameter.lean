module

public import SarnakK.DetectKConnected

/-!
# Integer parameter lattices and the positive averaging cube
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Central
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open scoped Classical BigOperators commutatorElement Manifold ContDiff

abbrev Parameters (ℓ : ℕ) := Fin ℓ → ℤ

variable {G : Type} [Group G] {ℓ L : ℕ}

def derivatives (g : Parameters ℓ → G) : List (Parameters ℓ) → Parameters ℓ → G
  | [] => g
  | a :: h => fun t => derivatives g h (t+a) * (derivatives g h t)⁻¹

def PolynomialPath (layer : ℕ → Subgroup G) (g : Parameters ℓ → G) :=
  ∀ l t, derivatives g l t ∈ layer l.length

def gridPoint (x : Fin ℓ → Fin L) : Parameters ℓ := fun i => 1 + (x i : ℕ)

def inBox (L : ℕ) (t : Parameters ℓ) := ∀ j, 0 < t j ∧ t j ≤ L

def average (L : ℕ) (F : G → ℂ) (g : Parameters ℓ → G) :=
  𝔼 x : Fin ℓ → Fin L, F (g (gridPoint x))

section arithmetic

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)
local notation "dK" => Module.finrank ℚ K

def cubeEquiv (L : ℕ) : (Fin dK → Fin L) ≃ ↥(cube e L) :=
  Equiv.ofBijective (fun v => ⟨e.symm (fun i => (v i : ℕ)),
    Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩) (by
      constructor
      · intro v w hvw
        exact funext fun i => Fin.ext (Int.ofNat_inj.mp
          (congrFun (e.symm.injective (congrArg Subtype.val hvw)) i))
      rintro ⟨x,hx⟩
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨v,rfl⟩)

omit [Group G] in
theorem cube_average (F : G → ℂ) (g : 𝓞 K → G) :
    average L F (g ∘ e.symm) = cubeMean e L F g := by
  apply Fintype.expect_equiv (cubeEquiv e L)
  intro v
  change F (g (e.symm (gridPoint v))) = F (g (firstPoint e + _))
  congr 2
  apply e.injective
  funext i
  rw [e.apply_symm_apply,firstPoint_coords]
  change 1 + ((v i : ℕ) : ℤ) = 1 + e (e.symm (fun j => (v j : ℕ))) i
  rw [e.apply_symm_apply]

variable {e} {X : PolynomialSpace e} {s M : ℕ}

theorem derivatives_comp (g : Parameters dK → X.G) (l : List (𝓞 K)) (t : 𝓞 K) :
    X.iterate (g ∘ e) l t = derivatives g (l.map e) (e t) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => rw [iterate,diff,ih,ih,List.map_cons,derivatives,map_add]

theorem parameter_comp (A : X.CentralData s M) (g : Parameters dK → X.G)
    (h : PolynomialPath A.layer g) : A.GroupPolynomial (g ∘ e) := by
  intro l t
  rw [derivatives_comp]
  simpa only [List.length_map] using h (l.map e) (e t)

theorem derivatives_pull (g : 𝓞 K → X.G) (l : List (Parameters dK)) (t : Parameters dK) :
    derivatives (g ∘ e.symm) l t = X.iterate g (l.map e.symm) (e.symm t) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [derivatives,ih,List.map_cons,iterate,diff,map_add]

theorem parameter_pull (A : X.CentralData s M) (g : 𝓞 K → X.G)
    (h : A.GroupPolynomial g) : PolynomialPath A.layer (g ∘ e.symm) := by
  intro l t
  rw [derivatives_pull]
  simpa only [List.length_map] using h (l.map e.symm) (e.symm t)

end arithmetic

end SarnakK.PrimeTransfer.MarkWave.Central
