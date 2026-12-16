module

public import SarnakK.DetectKLayers

/-! # Square and path-space filtrations -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators


open Subgroup
open scoped commutatorElement

variable {G Y : Type} [Group G] [Group Y] {i j k n m : ℕ}


namespace Layers

variable {F : Layers G} {a b c x y z w : G}


def square (F : Layers G) : Layers (G × G) where
  H i := {
    carrier := {p | p.1 ∈ F.H i ∧ p.2 ∈ F.H i ∧ p.1*p.2⁻¹ ∈ F.H (i+1)}
    one_mem' := by simp
    mul_mem' := by
      rintro a b ⟨hx,hy,h⟩ ⟨hz,hw,h'⟩
      exact ⟨(F.H i).mul_mem hx hz,(F.H i).mul_mem hy hw,F.diff_mul hx h h'⟩
    inv_mem' := by
      rintro a ⟨hx,hy,h⟩
      exact ⟨(F.H i).inv_mem hx,(F.H i).inv_mem hy,F.diff_inv hx h⟩ }
  down := by
    rintro i j hij p ⟨hx,hy,h⟩
    exact ⟨F.down hij hx,F.down hij hy,F.down (Nat.succ_le_succ hij) h⟩
  comm := by
    rintro i j p q ⟨hx,hy,h⟩ ⟨hz,hw,h'⟩
    exact ⟨F.comm hx hz,F.comm hy hw,F.diff_comm hy hz h h'⟩

def comap (F : Layers G) (f : Y →* G) : Layers Y where
  H i := (F.H i).comap f
  down := fun _ _ hij => Subgroup.comap_mono (F.down hij)
  comm := by
    intro i j x y hx hy
    rw [Subgroup.mem_comap,map_commutatorElement]
    exact F.comm hx hy

def pointwise (F : Layers G) : Layers (ℕ → G) where
  H i := {
    carrier := {f | ∀ n, f n ∈ F.H i}
    one_mem' := fun _ => (F.H i).one_mem
    mul_mem' := fun hx hy n => (F.H i).mul_mem (hx n) (hy n)
    inv_mem' := fun hx n => (F.H i).inv_mem (hx n) }
  down := fun _ _ hij _ hx n => F.down hij (hx n)
  comm := fun hx hy n => F.comm (hx n) (hy n)

def pairPath (G : Type) [Group G] : (ℕ → G) →* ((ℕ → G) × (ℕ → G)) where
  toFun f := (fun n => f (n+1),f)
  map_one' := rfl
  map_mul' _ _ := rfl

def jets (F : Layers G) : ℕ → Layers (ℕ → G)
  | 0 => F.pointwise
  | n+1 => (F.jets n).square.comap (pairPath G)

def poly (F : Layers G) : Layers (ℕ → G) where
  H i := ⨅ n, (F.jets n).H i
  down := by
    intro i j hij
    exact iInf_mono (fun n => (F.jets n).down hij)
  comm := by
    intro i j x y hx hy
    exact Subgroup.mem_iInf.mpr (fun n => (F.jets n).comm
      ((Subgroup.mem_iInf.mp hx) n) ((Subgroup.mem_iInf.mp hy) n))

variable {f g : ℕ → G}

theorem mem_poly : f ∈ F.poly.H i ↔ ∀ k, f ∈ (F.jets k).H i := Subgroup.mem_iInf

theorem value (hf : f ∈ F.poly.H i) (n : ℕ) : f n ∈ F.H i :=
  (show ∀ n, f n ∈ F.H i from mem_poly.mp hf 0) n

end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
