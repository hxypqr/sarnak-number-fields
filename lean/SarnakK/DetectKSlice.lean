module

public import SarnakK.DetectKTopRow

/-! # Linear characters on logarithmic subgroups -/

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


structure Slice {X : PolynomialSpace e} {s M : ℕ} (_A : X.CentralData s M) where
  H : Subgroup X.G
  V : Submodule ℝ (X.I → ℝ)
  mem : ∀ x, x ∈ H ↔ X.lieCoord s x ∈ V

def χ (_A : X.CentralData s M) (k : X.I → ℤ) (x : X.G) := form k (X.lieCoord s x)

namespace Slice

variable (U : Slice A)

def whole (A : X.CentralData s M) : Slice A := ⟨⊤,⊤,fun _ => by simp⟩

def rank := Module.finrank ℝ U.V

theorem rank_le : U.rank ≤ Fintype.card X.I := by
  simpa only [rank,Module.finrank_pi] using U.V.finrank_le

theorem range : Set.range (fun x : ↥U.H => X.lieCoord s x.val) = U.V := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact (U.mem _).mp x.property
  intro hv
  have he : X.lieCoord s (A.logarithm.symm v) = v := by
    rw [← A.log_eq,Equiv.apply_symm_apply]
  exact ⟨⟨_,(U.mem _).mpr (he.symm ▸ hv)⟩,he⟩

structure Character (k : X.I → ℤ) : Prop where
  nonzero : ¬U.V ≤ LinearMap.ker (form k)
  add : ∀ x ∈ U.H, ∀ y ∈ U.H, χ A k (x*y) = χ A k x + χ A k y

theorem zero (A : X.CentralData s M) (k : X.I → ℤ) : χ A k 1 = 0 := by
  have he : X.lieCoord s (1:X.G) = 0 := by rw [← A.columns_first,A.first_zero,map_zero]
  rw [χ,he,map_zero]

variable {U}

def Character.next (h : U.Character k) : Slice A where
  H := {
    carrier := {x | x ∈ U.H ∧ χ A k x = 0}
    one_mem' := ⟨U.H.one_mem,zero A k⟩
    mul_mem' := by
      rintro x y ⟨hx,he⟩ ⟨hy,hf⟩
      exact ⟨U.H.mul_mem hx hy,by rw [h.add _ hx _ hy,he,hf,zero_add]⟩
    inv_mem' := by
      rintro x ⟨hx,he⟩
      have hi := U.H.inv_mem hx
      have h' := h.add _ hx _ hi
      rw [mul_inv_cancel,zero,he,zero_add] at h'
      exact ⟨hi,h'.symm⟩ }
  V := U.V ⊓ LinearMap.ker (form k)
  mem := by
    intro x
    change (x ∈ U.H ∧ χ A k x = 0) ↔ _
    rw [U.mem,Submodule.mem_inf,LinearMap.mem_ker]
    rfl

theorem Character.rank_lt (h : U.Character k) : h.next.rank < U.rank := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge inf_le_left (fun hv => h.nonzero (hv.trans inf_le_right))

theorem Character.short (h : U.Character k) (hv : plane B U.V)
    (hr : Fintype.card X.I ≤ r) (hb : 2 ≤ B) (hk : Short.size B k) :
    plane (B^(r+5)) h.next.V := (hv.cut hr hk).mono (cut_bound hb le_rfl)

end Slice
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
