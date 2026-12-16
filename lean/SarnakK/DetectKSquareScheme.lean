module

public import SarnakK.DetectKTighten

/-! # The differenced square scheme in logarithmic coordinates -/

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

open Polynomial Interpolation
variable {I : Type} [Fintype I]

namespace Scheme
variable {C : Model G I} (S : Scheme C) {x y : G} {f : ℕ → G} {u v : I → ℝ}

variable {a : I → ℤ}


def pairPlane (V W : Submodule ℝ (I → ℝ)) : Submodule ℝ (I ⊕ I → ℝ) where
  carrier := {u | u ∘ Sum.inl ∈ V ∧ u ∘ Sum.inr ∈ V ∧ u ∘ Sum.inl-u ∘ Sum.inr ∈ W}
  zero_mem' := ⟨V.zero_mem,V.zero_mem,by simp⟩
  add_mem' := by
    rintro u v ⟨hx,hy,h⟩ ⟨hz,hw,h'⟩
    refine ⟨V.add_mem hx hz,V.add_mem hy hw,?_⟩
    change u ∘ Sum.inl+v ∘ Sum.inl-(u ∘ Sum.inr+v ∘ Sum.inr) ∈ W
    rw [add_sub_add_comm]
    exact W.add_mem h h'
  smul_mem' := by
    rintro a u ⟨hx,hy,h⟩
    refine ⟨V.smul_mem a hx,V.smul_mem a hy,?_⟩
    change a • (u ∘ Sum.inl) - a • (u ∘ Sum.inr) ∈ W
    rw [← smul_sub]
    exact W.smul_mem a h

def square (S : Scheme C) : Scheme C.double where
  F := S.F.square.reduced
  V i := pairPlane (S.V (max i 1)) (S.V (max i 1+1))
  same := rfl
  mem := by
    rintro i ⟨x,y⟩
    let k := max i 1
    change (x ∈ S.F.H k ∧ y ∈ S.F.H k ∧ x*y⁻¹ ∈ S.F.H (k+1)) ↔
      C.log x ∈ S.V k ∧ C.log y ∈ S.V k ∧ C.log x-C.log y ∈ S.V (k+1)
    constructor
    · rintro ⟨hx,hy,hd⟩
      exact ⟨(S.mem _ _).mp hx,(S.mem _ _).mp hy,S.log_congr hx hd⟩
    rintro ⟨hx,hy,hd⟩
    have h₁ := (S.mem _ _).mpr hx
    have h₂ := (S.mem _ _).mpr hy
    exact ⟨h₁,h₂,S.congr_of_log h₁ h₂ hd⟩

variable {S} {w : I ⊕ I → ℤ}

theorem compatible (h : S.square.F.Additive (C.double.char w))
    (h₀ : ∀ x ∈ S.F.H 1, ∀ y ∈ S.F.H 1, Layers.Box.bracket (C.double.char w) x y = 0) :
    S.Compatible (w ∘ Sum.inl) := by
  constructor
  · intro x hx y hy
    have ht := Layers.Box.vert_mul h hx hy
    rwa [C.char_vert] at ht
  intro x hx y hy
  have ht := h₀ x hx y hy
  rwa [Layers.Box.bracket,C.char_vert] at ht

theorem diagonal (h : S.square.F.Additive (C.double.char w)) :
    S.F.Additive (C.char (fun i => w (.inl i)+w (.inr i))) := by
  have ht := Layers.Box.diag_add h
  rw [C.char_diag] at ht
  intro x hx y hy
  exact ht x (S.start hx) y (S.start hy)

end Scheme
end SarnakK.PrimeTransfer.MarkWave.OneParameter
