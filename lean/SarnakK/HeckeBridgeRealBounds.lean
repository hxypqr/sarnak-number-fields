module

public import SarnakK.HeckeBridgeSequence
public import SarnakK.HeckeBridgeTower

/-!
# Complexity bounds for the mesh and angular choices

A fixed ambient dimension turns the covering loss in the terminal
cell selection into a fixed polynomial. Bounding the reciprocals of
the bias and angular width therefore suffices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

def RealTowerBound (x : ℕ → ℝ) : Prop :=
  ∃ f : ℕ → ℕ, TowerBound f ∧ ∀ j, x j ≤ (f j:ℝ)

namespace RealTowerBound

variable {x y : ℕ → ℝ}

theorem mono (hy : RealTowerBound y) (h : ∀ j, x j ≤ y j) : RealTowerBound x := by
  obtain ⟨f,hf,hfy⟩ := hy
  exact ⟨f,hf,fun j => (h j).trans (hfy j)⟩

theorem const (C : ℝ) : RealTowerBound (fun _ => C) := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact ⟨fun _ => n,TowerBound.const n,fun _ => hn.le⟩

theorem add (hx : RealTowerBound x) (hy : RealTowerBound y) :
    RealTowerBound (fun j => x j+y j) := by
  obtain ⟨f,hf,hfx⟩ := hx
  obtain ⟨g,hg,hgy⟩ := hy
  exact ⟨_,hf.add hg,fun j => by simpa only [Nat.cast_add] using add_le_add (hfx j) (hgy j)⟩

theorem mul (hx : RealTowerBound x) (hy : RealTowerBound y) (hy' : ∀ j, 0 ≤ y j) :
    RealTowerBound (fun j => x j*y j) := by
  obtain ⟨f,hf,hfx⟩ := hx
  obtain ⟨g,hg,hgy⟩ := hy
  refine ⟨_,hf.mul hg,fun j => ?_⟩
  simpa only [Nat.cast_mul] using mul_le_mul (hfx j) (hgy j) (hy' j) (Nat.cast_nonneg _)

theorem pow (hx : RealTowerBound x) (hx' : ∀ j, 0 ≤ x j) (d : ℕ) :
    RealTowerBound (fun j => (x j)^d) := by
  obtain ⟨f,hf,hfx⟩ := hx
  refine ⟨_,hf.pow d,fun j => ?_⟩
  simpa only [Nat.cast_pow] using pow_le_pow_left₀ (hx' j) (hfx j) d

theorem inv_half (hx : RealTowerBound (fun j => (x j)⁻¹)) :
    RealTowerBound (fun j => (x j/2)⁻¹) := by
  refine (hx.mul (const 2) (fun _ => by norm_num)).mono fun j => ?_
  rw [inv_div,div_eq_mul_inv,mul_comm]

theorem cell {ξ δ c : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (hξ : ∀ j, 0 < ξ j) (hδ : ∀ j, 0 < δ j)
    (he : RealTowerBound (fun j => (ξ j)⁻¹)) (hd : RealTowerBound (fun j => (δ j)⁻¹))
    (hc : ∀ j, (c j)⁻¹ ≤ C*(1+(ξ j)⁻¹)^d*(δ j)⁻¹) :
    RealTowerBound (fun j => (c j)⁻¹) := by
  have hp (j : ℕ) : 0 ≤ 1+(ξ j)⁻¹ := by have := hξ j; positivity
  have h := ((const 1).add he).pow hp d
  have h' := (const C).mul h (fun j => pow_nonneg (hp j) d)
  exact (h'.mul hd (fun j => (inv_pos.mpr (hδ j)).le)).mono hc

end RealTowerBound

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
  {S : Set (𝓞 K → ℂ)} {L δ : ℝ} {A : BallSupply K}

structure MeshSequence.Bounded (q : MeshSequence A e S L δ) : Prop where
  jumps : TowerBound q.N
  width : TowerBound (fun k => (q.p k).width)
  steps : TowerBound (fun k => (q.p k).steps)
  bias : RealTowerBound (fun k => (q.v k)⁻¹)

theorem MeshSequence.Bounded.cuts {q : MeshSequence A e S L δ} (b : q.Bounded) :
    TowerBound (meshCuts K q.p) := by
  refine ((TowerBound.const (2*Module.finrank ℚ K)).add
    (b.steps.sum.mul (TowerBound.const (4*Module.finrank ℚ K)))).mono fun k => ?_
  exact (meshCuts_eq _ _ _).le

end SarnakK.Hecke
