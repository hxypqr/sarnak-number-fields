module

public import SarnakK.DetectKNonabelian

/-! # Rational planes with short integral generators -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Short
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B C : ℕ} {k : I → ℤ}
    {V : Submodule ℝ (I → ℝ)}


def row (v : I → ℤ) : I → ℝ := fun i => v i

def size (B : ℕ) (v : I → ℤ) := ∀ i, (v i).natAbs ≤ B

def plane (B : ℕ) (V : Submodule ℝ (I → ℝ)) :=
  V ≤ Submodule.span ℝ (row '' {v | size B v ∧ row v ∈ V})

def pairing (k v : I → ℤ) := ∑ i, k i * v i

theorem pairing_eq (k v : I → ℤ) : (pairing k v:ℝ) = form k (row v) := by
  simp only [pairing,Int.cast_sum,Int.cast_mul]
  rfl

theorem pairing_bound (hr : Fintype.card I ≤ r) (hk : size B k) {v : I → ℤ}
    (hv : size C v) : (pairing k v).natAbs ≤ r*(B*C) := by
  have h : |pairing k v| ≤ (r:ℤ)*(B*C) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : I, ((B:ℤ)*C) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,← Int.natCast_natAbs,← Int.natCast_natAbs]
        exact mul_le_mul (by exact_mod_cast hk i) (by exact_mod_cast hv i)
          (by positivity) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        gcongr
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

omit [Fintype I] in
theorem plane.eq (h : plane B V) :
    Submodule.span ℝ (row '' {v | size B v ∧ row v ∈ V}) = V := by
  exact le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨v,hv,rfl⟩; exact hv.2)) h

omit [Fintype I] in
theorem plane.mono (h : plane B V) (hle : B ≤ C) : plane C V := by
  exact h.trans (Submodule.span_mono (Set.image_mono (fun _ hh =>
    ⟨fun i => (hh.1 i).trans hle,hh.2⟩)))

omit [Fintype I] in
theorem plane.height (hb : 0 < B) (h : plane B V) : PlaneHeight B (V : Set (I → ℝ)) := by
  refine ⟨_,by rw [h.eq],?_⟩
  rintro _ ⟨v,hv,rfl⟩ i
  apply SmallRat.rational
  exact ⟨v i,1,by decide,hv.1 i,hb,by rw [Nat.cast_one,one_mul]; rfl⟩

theorem top (I : Type) [Fintype I] (hb : 0 < B) : plane B (⊤ : Submodule ℝ (I → ℝ)) := by
  intro x _
  have he : (∑ i, x i • row (Pi.single i 1)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,row,Pi.single_apply]
  rw [← he]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨Pi.single i 1,⟨?_,Submodule.mem_top⟩,rfl⟩))
  intro j
  rw [Pi.single_apply]
  split <;> simp
  exact hb

theorem plane.active (h : plane B V) (hk : ¬V ≤ LinearMap.ker (form k)) :
    ∃ v, size B v ∧ row v ∈ V ∧ pairing k v ≠ 0 := by
  by_contra! hn
  apply hk
  refine h.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨v,hv,rfl⟩
  change form k (row v) = 0
  rw [← pairing_eq,hn v hv.1 hv.2,Int.cast_zero]

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Short
