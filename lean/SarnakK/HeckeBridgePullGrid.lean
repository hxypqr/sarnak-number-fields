module

public import SarnakK.HeckeBridgeTensorLip
public import SarnakK.RowEnclosure

/-!
# Interpolation on a sublattice followed by inverse affine substitution
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open OrdinaryLaw Malcev
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {b p : 𝓞 K} {n h L : ℕ} {B R : ℝ} {f : 𝓞 K → ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K

def PositiveBox (e : Coordinates K) (L : ℕ) (t : 𝓞 K) :=
  ∀ j, 0 < e t j ∧ e t j ≤ L

theorem PositiveBox.raw {t : 𝓞 K} (ht : PositiveBox e L t) : ‖rawTime e t‖ ≤ L := by
  apply (raw_centred e (Nat.cast_nonneg _) t).mp
  rw [mem_centredBox,Nat.floor_natCast]
  intro i
  obtain ⟨_,_⟩ := ht i
  omega

theorem nodes_integral (e : Coordinates K) (hl : d+1 ≤ L) (x : V)
    (hx : ∀ i, Nodes d L (x i)) :
    ∃ t, PositiveBox e L t ∧ rawTime e t = x := by
  choose r hr he using hx
  let t := e.symm (fun j => ((stride d L * (r j + 1):ℕ):ℤ))
  have ht (j) : e t j = ((stride d L * (r j + 1):ℕ):ℤ) :=
    congrFun (e.apply_symm_apply _) _
  refine ⟨t,fun j => ?_,funext fun j => ?_⟩
  · rw [ht]
    have h₁ := Nat.mul_pos (stride_pos hl) (Nat.succ_pos (r j))
    have h₂ : stride d L * (r j + 1) ≤ L :=
      Nat.cast_le (α := ℝ) |>.mp (node_small (L := L) (hr j))
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  change (e t j:ℝ) = _
  rw [ht,he,node,Int.cast_natCast]

theorem pull_grid (hf : Extends e d f) (hl : d+1 ≤ L)
    (hb : ∀ t, PositiveBox e L t → |f (b+p*t)| ≤ B) :
    ∃ g : V → ℝ, OnLines d g ∧ Sampled d L B g ∧
      ∀ x : 𝓞 K, ∀ y : V, timeMul e p y = rawTime e (x-b) → f x = g y := by
  obtain ⟨F,hF,h⟩ := hf
  refine ⟨_,hF.affine (rawTime e b) (timeMul e p).toLinearMap,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := nodes_integral e hl x hx
    change |F (rawTime e b + timeMul e p (rawTime e t))| ≤ B
    rw [timeMul_raw,← map_add,h]
    exact hb _ ht
  intro x y he
  change f x = F (rawTime e b + timeMul e p y)
  rw [he,← map_add,add_sub_cancel,h]

def unscale (e : Coordinates K) (b : 𝓞 K) (hp : p ≠ 0) (x : 𝓞 K) :=
  (timeMulEquiv e hp).symm (rawTime e (x-b))

theorem timeMul_unscale (hp : p ≠ 0) (e : Coordinates K) (b x : 𝓞 K) :
    timeMul e p (unscale e b hp x) = rawTime e (x-b) :=
  (timeMulEquiv e hp).apply_symm_apply _

theorem unscale_value {a : 𝓞 K} (hp : p ≠ 0) (hf : Extends e d f) (hl : d+1 ≤ L)
    (hr : 0 ≤ R) (hb : ∀ t, PositiveBox e L t → |f (b+p*t)| ≤ B)
    (ha : ‖unscale e b hp a‖ ≤ R*L) :
    |f a| ≤ boxCost d dK R * B := by
  obtain ⟨g,hg,h₁,h₂⟩ := pull_grid hf hl hb
  rw [h₂ _ _ (timeMul_unscale hp _ _ _),← Fintype.card_fin dK]
  exact box_bound hg hl hr h₁ ha

theorem unscale_lip {a c : 𝓞 K} (hp : p ≠ 0) (hf : Extends e d f) (hl : d+1 ≤ L)
    (hr : 0 ≤ R) (hb : ∀ t, PositiveBox e L t → |f (b+p*t)| ≤ B)
    (ha : ‖unscale e b hp a‖ ≤ R*L) (hc : ‖unscale e b hp c‖ ≤ R*L) :
    |f a-f c| ≤ lipCost d dK R * B * (‖unscale e b hp a-unscale e b hp c‖/L) := by
  obtain ⟨g,hg,h₁,h₂⟩ := pull_grid hf hl hb
  rw [h₂ _ _ (timeMul_unscale hp _ _ _),h₂ _ _ (timeMul_unscale hp _ _ _)]
  simpa only [Fintype.card_fin] using box_lip hg hl hr h₁ ha hc

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
