module

public import SarnakK.MixedKKaiCube

/-!
# Residue conditions at all but one vertex determine the entire cube

At order two or above a single omitted vertex causes no ambiguity.
Consequently the Gowers estimate for the prime error can be used
without any restriction of that error to a congruence class.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


theorem cube_missing {R : Type} [CommRing R] (hm : 2 ≤ m) (z : CubeSpace R m)
    (v : Finset (Fin m)) (h : ∀ u ≠ v, vertex R u z = 0) : z = 0 := by
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  have h₁ (i : Fin m) (hi : {i} ≠ v) : z.1 + z.2 i = 0 := by
    simpa [vertex] using h {i} hi
  have h₂ (i j : Fin m) (hij : i ≠ j) (hij' : {i,j} ≠ v) :
      z.1 + (z.2 i + z.2 j) = 0 := by
    simpa [vertex,hij] using h {i,j} hij'
  have hz : z.1 = 0 := by
    by_cases hv : v = ∅
    · obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin m)
      have hi := h₁ i (by simp [hv])
      have hj := h₁ j (by simp [hv])
      have he := h₂ i j hij (by simp [hv])
      rw [← add_assoc,hi,zero_add] at he
      simpa only [he,add_zero] using hj
    simpa [vertex] using h ∅ (Ne.symm hv)
  refine Prod.ext hz (funext fun i => ?_)
  change z.2 i = 0
  by_cases hv : {i} = v
  · obtain ⟨j,hj⟩ := exists_ne i
    have he := h₁ j (by rw [← hv]; simpa using hj)
    have hij : ({i,j} : Finset (Fin m)) ≠ v := by
      intro he'
      have h' : j ∈ v := he' ▸ (show j ∈ ({i,j} : Finset (Fin m)) by simp)
      exact hj (by simpa only [← hv,Finset.mem_singleton] using h')
    rw [hz,zero_add] at he
    simpa only [hz,he,zero_add,add_zero] using h₂ i j hj.symm hij
  simpa only [hz,zero_add] using h₁ i hv

theorem cube_determined {R : Type} [CommRing R] (hm : 2 ≤ m) (x b : CubeSpace R m)
    (v : Finset (Fin m)) (h : ∀ u ≠ v, vertex R u x = vertex R u b) : x = b :=
  sub_eq_zero.mp (cube_missing hm (x-b) v (fun u hu => by rw [map_sub,h u hu,sub_self]))

def agrees (a : Residues K w m) (u : Finset (Fin m)) (x : 𝓞 K) : Prop :=
  ∀ p : Small w, reduceMod K p.val x = vertex (ModRing K p.val) u (a p)

theorem agrees_cube (hm : 2 ≤ m) (a : Residues K w m)
    (v : Finset (Fin m)) (B : Finset (𝓞 K)) (x : B × (Fin m → B)) :
    residueOf K w B m x = a ↔
      ∀ u ∈ Finset.univ.erase v, agrees a u (cubeVertex B m x u) := by
  have he (u : Finset (Fin m)) (p : Small w) :
      reduceMod K p.val (cubeVertex B m x u) =
        vertex (ModRing K p.val) u (residueOf K w B m x p) := by
    change reduceMod K p.val (_ + ∑ i ∈ u, _) =
      reduceMod K p.val _ + ∑ i ∈ u, reduceMod K p.val ((x.2 i:𝓞 K)-x.1)
    rw [map_add,map_sum]
  constructor
  · rintro rfl u _ p
    exact he u p
  intro h
  funext p
  refine cube_determined hm _ _ v fun u hu => ?_
  rw [← he]
  exact h u (Finset.mem_erase.mpr ⟨hu,Finset.mem_univ _⟩) p

theorem residue_product (hm : 2 ≤ m) (a : Residues K w m) (v : Finset (Fin m))
    (B : Finset (𝓞 K)) (x : B × (Fin m → B)) (f : Finset (Fin m) → 𝓞 K → ℝ) :
    (∏ u ∈ Finset.univ.erase v, if agrees a u (cubeVertex B m x u)
      then f u (cubeVertex B m x u) else 0) =
    if residueOf K w B m x = a then
      ∏ u ∈ Finset.univ.erase v, f u (cubeVertex B m x u) else 0 := by
  split_ifs with h
  · exact Finset.prod_congr rfl fun u hu => ite_eq_left ((agrees_cube hm a v B x).mp h u hu)
  have h' := mt (agrees_cube hm a v B x).mpr h
  push Not at h'
  obtain ⟨u,hu,hne⟩ := h'
  exact Finset.prod_eq_zero hu (ite_eq_right hne)

end SarnakK.PrimeClasses.Kai
