module

public import SarnakK.PlaneKLieDegree

/-!
# First-kind coordinates for a nilpotent group

The nonlinear part of the BCH product is a fixed rational linear
combination of iterated brackets. This interface leaves the choice of
that finite combination open. In particular it needs no numerical
height estimate for the universal BCH coefficients as the step varies.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

structure StructureConstants (r s M : ℕ) where
  wt : Fin r → ℕ
  pos : ∀ i, 0 < wt i
  order : Monotone wt
  bound : ∀ i, wt i ≤ s
  c : Fin r → Fin r → Fin r → ℚ
  num : ∀ i j k, (c i j k).num.natAbs ≤ M
  den : ∀ i j k, (c i j k).den ≤ M
  grade : ∀ i j k, c i j k ≠ 0 → wt j + wt k ≤ wt i

variable {A : Type} [CommRing A] [Algebra ℚ A]

def bracket (B : StructureConstants r s M) (x y : Fin r → A) (i : Fin r) :=
  ∑ j, ∑ k, algebraMap ℚ A (B.c i j k) * (x j * y k)

inductive Word where
  | x
  | y
  | comm (a b : Word)

def Word.run (B : StructureConstants r s M) (x y : Fin r → A) : Word → Fin r → A
  | .x => x
  | .y => y
  | .comm a b => bracket B (a.run B x y) (b.run B x y)

inductive Series where
  | zero
  | more (q : ℚ) (a b : Word) (t : Series)

def Series.run (B : StructureConstants r s M) (x y : Fin r → A) : Series → Fin r → A
  | .zero => 0
  | .more q a b t => fun i =>
    algebraMap ℚ A q * bracket B (a.run B x y) (b.run B x y) i + t.run B x y i

def Series.height : Series → ℕ
  | .zero => 1
  | .more q _ _ t => q.num.natAbs + q.den + t.height

def bch (T : Series) (B : StructureConstants r s M) (x y : Fin r → A) (i : Fin r) :=
  x i + y i + T.run B x y i

variable (B : StructureConstants r s M)
    {A' : Type} [CommRing A'] [Algebra ℚ A'] (f : A →ₐ[ℚ] A') (x y : Fin r → A)

theorem bracket_map : f ∘ bracket B x y = bracket B (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply,bracket,map_sum,map_mul,AlgHom.commutes]

theorem Word.map (v : Word) : f ∘ v.run B x y = v.run B (f ∘ x) (f ∘ y) := by
  induction v with
  | x | y => rfl
  | comm a b ih₁ ih₂ => rw [run,run,bracket_map,ih₁,ih₂]

theorem Series.map (T : Series) : f ∘ T.run B x y = T.run B (f ∘ x) (f ∘ y) := by
  induction T with
  | zero => funext; simp only [run,Function.comp_apply,Pi.zero_apply,map_zero]
  | more q a b t ih =>
    funext i
    have hb := congrFun (bracket_map B f (a.run B x y) (b.run B x y)) i
    rw [a.map,b.map,Function.comp_apply] at hb
    have hh := congrFun ih i
    rw [Function.comp_apply] at hh
    rw [run,run,Function.comp_apply,map_add,map_mul,AlgHom.commutes,hb,hh]

theorem bch_map (T : Series) : f ∘ bch T B x y = bch T B (f ∘ x) (f ∘ y) := by
  funext i
  have he := congrFun (T.map B f x y) i
  simp only [Function.comp_apply] at he
  simp only [bch,Function.comp_apply,map_add,he]
  
end SarnakK.Hecke.CoordinateInverse.Lie
