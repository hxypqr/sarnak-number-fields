module

public import SarnakK.HeckeBridgeSlideCube

/-!
# Uniform extraction of a large correlation with a fixed observable
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

open Hecke OrdinaryLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {e : Coordinates K} {p : 𝓞 K} {q L H N : ℕ}

open Vertical
variable {P : Finset (𝓞 K)} {d : ↥P} {r : PrimeAlphabet P d} [Fintype (PrimeAlphabet P d)]
local notation "W" => Slice (cubeClasses e P N) d r

abbrev Packed (e : Coordinates K) (P : Finset (𝓞 K)) (N : ℕ) (d : ↥P)
    [Fintype (PrimeAlphabet P d)] (r : PrimeAlphabet P d) :=
  SliceBounds e d.val N r (fun v : Slice (cubeClasses e P N) d r => v.val.val)

variable {δ : ℝ} {u : ℕ}

theorem Packed.interior (b : Packed e P N d r) (B : Fin u → LinearCut K)
    (hs : 0 < H) (hn : ‖timeMul e d.val‖ * ((H * spacing dK q L:ℕ):ℝ) ≤ N)
    (hb : ((u + 2*dK:ℕ):ℝ) * 56^dK ≤ (H:ℝ)*δ) :
    ∃ (I : Finset W) (T : ↥I → ↥(cube e L) → W),
      (Fintype.card W:ℝ) - Fintype.card ↥I ≤ Fintype.card W * δ ∧
      (∀ i, FullCube e P N d r q L i.val (T i)) ∧
      ∀ i t j, cutAt (B j) i.val.val.val ↔ cutAt (B j) (T i t).val.val := by
  obtain ⟨I,hI,h⟩ := b.clear B hs hn
  let T (i : ↥I) (t : ↥(cube e L)) : W :=
    ⟨⟨_,(h i.val i.property t.val t.property).1⟩,by
      change latticeClass d.val (i.val.val.val + d.val*(q • t.val)) = r
      rw [map_add,map_mul,class_prime,zero_mul,add_zero]
      exact i.val.property⟩
  refine ⟨I,T,?_,fun i t => rfl,fun i t => (h _ i.property _ t.property).2⟩
  rw [Fintype.card_coe]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hs : (0:ℝ) < H)
  refine hI.trans ?_
  rw [← mul_assoc,mul_comm _ (Fintype.card W:ℝ),mul_assoc,mul_comm δ]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

omit [Fintype (PrimeAlphabet P d)] in
theorem FullCube.injective {I : Finset W} {T : ↥I → ↥(cube e L) → W}
    (h : ∀ i, FullCube e P N d r q L i.val (T i)) (t : ↥(cube e L)) :
    Function.Injective (fun i => T i t) := by
  intro i j he
  have he' : (T i t).val.val = (T j t).val.val := congrArg (fun v : W => v.val.val) he
  rw [h i t,h j t] at he'
  exact Subtype.ext (Subtype.ext (Subtype.ext (add_right_cancel he')))

variable {X : Type} {m : ℕ} {s : X → Fin m → ℝ} {F : ↥(cube e N) → X → ℝ}

theorem frozen_cube [Nonempty W] (b : Packed e P N d r)
    (c : CircleShift X) (hF : Allowed e N s u F)
    (hcont : ∀ v x, Continuous (fun z => F v (c.act z x)))
    (hs : 0 < H) (hL : 0 < L) (hδ : 0 < δ)
    (hn : ∀ q : ℕ, 0 < q → q ≤ u → ‖timeMul e d.val‖ * ((H * spacing dK q L:ℕ):ℝ) ≤ N)
    (hb : ((u + 2*dK:ℕ):ℝ) * 56^dK ≤ (H:ℝ)*δ)
    (hu : (u:ℝ) ≤ (H:ℝ)*δ) (y : W → X) (k : ℤ)
    (hh : 3*δ < ‖𝔼 v : W, c.project k (F v.val) (y v)‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ u ∧ ∃ (v : W) (T : ↥(cube e L) → W),
      FullCube e P N d r q L v T ∧ δ < ‖𝔼 t, c.project k (F v.val) (y (T t))‖ := by
  obtain ⟨h₁,q,hq,hq',B,hB⟩ := hF
  obtain ⟨I,T,hI,hT,h⟩ := b.interior B hs (hn q hq hq') hb
  have : Nonempty ↥(cube e L) := Finset.card_pos.mp (by rw [card_cube]; positivity) |>.to_subtype
  let f (v : W) := c.project k (F v.val) (y v)
  let g (i : ↥I) (t : ↥(cube e L)) := c.project k (F i.val.val) (y (T i t))
  have hg (i : ↥I) (t : ↥(cube e L)) : ‖f (T i t) - g i t‖ ≤ δ := by
    refine c.project_variation k (hcont _ _) (hcont _ _) ?_
    intro z
    have hm : reduceMod K q (T i t).val.val = reduceMod K q i.val.val.val := by
      rw [hT i t,slide_mod]
    refine (hB _ _ hm (fun j => (h i t j).symm) _ _).trans ?_
    rw [sub_self,norm_zero,add_zero,hT i t]
    refine (mul_le_mul_of_nonneg_left (slide_norm b.pos hs (hn q hq hq') _ t.property)
      (Nat.cast_nonneg _)).trans ?_
    rwa [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hs),mul_comm δ]
  obtain ⟨i,hi⟩ := freeze_subcube T (FullCube.injective hT) hI hδ.le
    (f := f) (fun v => c.project_norm k (h₁ v.val) (y v)) hh g hg
  exact ⟨q,hq,hq',i.val,T i,hT i,hi⟩

end SarnakK.PrimeTransfer.MarkWave
