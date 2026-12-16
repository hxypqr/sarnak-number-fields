module

public import SarnakK.DetectKTrackRead

/-! # Realizing the ambient model and every rational logarithmic slice -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators


open Polynomial PowerPath Interpolation
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} {A : X.CentralData s M}
    {f g : ℕ → X.G} {u v : X.I → ℝ}


open Horizontal
open scoped commutatorElement

def model (A : X.CentralData s M) : Model X.G X.I where
  log := A.logarithm
  one := by rw [A.log_eq,← A.columns_first,A.first_zero,map_zero]
  plus := by
    intro v a b
    have he (t : ℝ) : A.logarithm.symm (t • v) = A.flow (A.logarithm.symm v) t := by
      rw [Equiv.symm_apply_eq,A.log_eq,A.lie_flow,← A.log_eq,Equiv.apply_symm_apply]
    rw [he,he,he,A.flow_add]
  trace := Track X
  powers := track_powers A
  mul := track_mul A
  inv := track_inv A
  read := track_read A

theorem model_log (A : X.CentralData s M) (x : X.G) : (model A).log x = X.lieCoord s x :=
  A.log_eq x

theorem model_char (A : X.CentralData s M) (k : X.I → ℤ) :
    (model A).char k = χ A k := by
  funext x
  rw [Model.char,model_log,χ]

def initial (U : Horizontal.Slice A) : Scheme (model A) where
  F := {
    H := fun i => U.H ⊓ A.layer i
    down := fun _ _ hij => inf_le_inf_left _ (A.descending hij)
    comm := by
      rintro i j x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      refine ⟨?_,A.bracket i j (Subgroup.commutator_mem_commutator hx' hy')⟩
      rw [commutatorElement_def]
      exact U.H.mul_mem (U.H.mul_mem (U.H.mul_mem hx hy) (U.H.inv_mem hx)) (U.H.inv_mem hy) }
  V := fun i => U.V ⊓ Short.low X.degree i
  same := by simp [A.layer_zero,A.layer_one]
  mem := by
    intro i x
    change x ∈ U.H ⊓ A.layer i ↔ (model A).log x ∈ U.V ⊓ Short.low X.degree i
    rw [Subgroup.mem_inf,U.mem,Submodule.mem_inf,mem_low,model_log,log_level A]

variable {r B : ℕ} {U : Horizontal.Slice A}

theorem initial_one (U : Horizontal.Slice A) : (initial U).F.H 1 = U.H := by
  change U.H ⊓ A.layer 1 = _
  rw [A.layer_one,inf_top_eq]

theorem initial_short (hr : Fintype.card X.I ≤ r) (hB : 2 ≤ B) (hu : plane B U.V) (i : ℕ) :
    plane (B^((r+5)^r)) ((initial U).V i) := hu.low hr hB X.degree i

end SarnakK.PrimeTransfer.MarkWave.OneParameter
