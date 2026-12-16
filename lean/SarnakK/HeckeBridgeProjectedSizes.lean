module

public import SarnakK.HeckeBridgeSubgroupBounds
public import SarnakK.HeckeBridgeFlagBudgets

/-!
# Products and inverses of smooth and rational lifts on the projected path group
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

def pack (F : Flag e S d k s) (N V : ℕ) :=
  F.projectedSizes N V V.factorial

theorem pack_smooth (hx : (F.projectedSizes N W q).smooth x)
    (hw : W ≤ V) : (F.pack N V).smooth x := by
  obtain ⟨f,hf,he,h⟩ := hx
  exact ⟨f,hf,he,fun t ht => (h t ht).trans (Nat.cast_le.mpr hw)⟩

theorem pack_rational (hx : (F.projectedSizes N W q).rational x)
    (hq : q ∣ V.factorial) : (F.pack N V).rational x := by
  obtain ⟨f,hf,he,h⟩ := hx
  exact ⟨f,hf,he,fun h' => (h h').enlarge hq⟩

theorem pack_increase (hx : (F.pack N W).rational x)
    (hw : W ≤ V) : (F.pack N V).rational x :=
  pack_rational hx (Nat.factorial_dvd_factorial hw)

theorem pack_one (h : F.Arithmetic) (N V : ℕ) :
    (F.pack N V).smooth 1 ∧ (F.pack N V).rational 1 := by
  refine ⟨⟨_,F.constant 1,fun _ => map_one _,?_⟩,⟨_,F.constant 1,fun _ => map_one _,?_⟩⟩
  · intro t _
    rw [h.law.zero,norm_zero]
    positivity
  intro m a b _ j
  rw [h.law.zero]
  exact Cong.zero

def inverseSize (k s W : ℕ) :=
  reach k s (1+W) + cost k.factorial s W.factorial

def productSize (k s W V : ℕ) :=
  reach k s (1+W+V) + productCost k.factorial s W.factorial V.factorial

theorem factorial_size {f : ℕ → ℕ} (hf : TowerBound f) :
    TowerBound (fun n => (f n).factorial) :=
  (variable_power hf hf).mono (fun _ => Nat.factorial_le_pow _)

theorem inverseSize_tower {k s W : ℕ → ℕ} (hk : TowerBound k) (hs : TowerBound s)
    (hW : TowerBound W) : TowerBound (fun n => inverseSize (k n) (s n) (W n)) :=
  (reach_tower hk hs ((TowerBound.const 1).add hW)).add
    (cost_tower (factorial_size hk) hs (factorial_size hW))

theorem productSize_tower {k s W V : ℕ → ℕ} (hk : TowerBound k) (hs : TowerBound s)
    (hW : TowerBound W) (hV : TowerBound V) :
    TowerBound (fun n => productSize (k n) (s n) (W n) (V n)) :=
  (reach_tower hk hs (((TowerBound.const 1).add hW).add hV)).add
    (productCost_tower (factorial_size hk) hs (factorial_size hW) (factorial_size hV))

theorem Arithmetic.smooth_inv (h : F.Arithmetic) (hx : (F.pack N W).smooth x) :
    (F.pack N (inverseSize k s W)).smooth x⁻¹ := by
  obtain ⟨f,hf,he,h'⟩ := hx
  refine ⟨f⁻¹,S.paths.inv_mem hf,fun t => by simp only [Pi.inv_apply,map_inv,he],?_⟩
  intro t ht
  exact (h.inv_box (Nat.le_add_right 1 W)
    ((h' t ht).trans (Nat.cast_le.mpr (Nat.le_add_left _ _)))).trans
      (Nat.cast_le.mpr (Nat.le_add_right _ _))

theorem Arithmetic.rational_inv (h : F.Arithmetic) (hx : (F.pack N W).rational x) :
    (F.pack N (inverseSize k s W)).rational x⁻¹ := by
  obtain ⟨f,hf,he,h'⟩ := hx
  refine ⟨f⁻¹,S.paths.inv_mem hf,fun t => by simp only [Pi.inv_apply,map_inv,he],?_⟩
  intro m a b hab
  exact (h'.inverse h.law.laws hab).enlarge (Nat.dvd_factorial
    (cost_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.le_add_left _ _))

theorem Arithmetic.smooth_mul (h : F.Arithmetic) (hx : (F.pack N W).smooth x)
    (hy : (F.pack N V).smooth y) : (F.pack N (productSize k s W V)).smooth (x*y) := by
  obtain ⟨f,hf,he,h'⟩ := hx
  obtain ⟨g,hg,he',h''⟩ := hy
  refine ⟨f*g,S.paths.mul_mem hf hg,fun t => by simp only [Pi.mul_apply,map_mul,he,he'],?_⟩
  intro t ht
  have hw : W ≤ 1+W+V := by omega
  have hv : V ≤ 1+W+V := by omega
  exact (h.product (by omega : 1 ≤ 1+W+V)
    ((h' t ht).trans (Nat.cast_le.mpr hw)) ((h'' t ht).trans (Nat.cast_le.mpr hv))).trans
      (Nat.cast_le.mpr (Nat.le_add_right _ _))

theorem Arithmetic.rational_mul (h : F.Arithmetic) (hx : (F.pack N W).rational x)
    (hy : (F.pack N V).rational y) : (F.pack N (productSize k s W V)).rational (x*y) := by
  obtain ⟨f,hf,he,h'⟩ := hx
  obtain ⟨g,hg,he',h''⟩ := hy
  refine ⟨f*g,S.paths.mul_mem hf hg,fun t => by simp only [Pi.mul_apply,map_mul,he,he'],?_⟩
  intro m a b hab
  exact (h'.product h'' h.law.laws hab).enlarge (Nat.dvd_factorial
    (productCost_pos (Nat.factorial_pos _) (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.le_add_left _ _))

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
