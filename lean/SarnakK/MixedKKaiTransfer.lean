module

public import SarnakK.MixedKKaiBound
public import SarnakK.MixedKKaiMissing

/-!
# Transfer of a mixed prime cube in a prescribed CRT class

We telescope over the vertices carrying a prime weight. On each
difference all congruence conditions move to the other vertices.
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


variable {H : Type} [CommRing H] [Fintype H]
    {B : Finset (𝓞 K)} {ρ : 𝓞 K →+ H} {M : ℝ}
    {F G : Finset (Fin m) → 𝓞 K → ℝ} {f : 𝓞 K → ℝ}

def classSum (B : Finset (𝓞 K)) (a : Residues K w m)
    (F : Finset (Fin m) → 𝓞 K → ℝ) : ℝ :=
  ∑ x ∈ cubesIn B m, if residueOf K w B m x = a then
    ∏ u, F u (cubeVertex B m x u) else 0

theorem classSum_one (hm : 2 ≤ m) (a : Residues K w m) (v : Finset (Fin m))
    (h : ∀ u ≠ v, F u = G u) (he : ∀ t, F v t - G v t = f t) :
    classSum B a F - classSum B a G =
      cornerSum B v f (fun u t => if agrees a u t then F u t else 0) := by
  rw [classSum,classSum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [residue_product hm a v B x F]
  split_ifs with ha
  · have hp : (∏ u ∈ Finset.univ.erase v, G u (cubeVertex B m x u)) =
        ∏ u ∈ Finset.univ.erase v, F u (cubeVertex B m x u) :=
      Finset.prod_congr rfl (fun u hu => by rw [h u (Finset.ne_of_mem_erase hu)])
    rw [← Finset.mul_prod_erase _ (fun u => F u (cubeVertex B m x u)) (Finset.mem_univ v),
      ← Finset.mul_prod_erase _ (fun u => G u (cubeVertex B m x u)) (Finset.mem_univ v),
      hp,← sub_mul,he]
  rw [sub_zero,mul_zero]

theorem classSum_bound (hB : PreservesDiff B ρ) (hm : 2 ≤ m) (a : Residues K w m)
    (hM : 0 < M) (S : Finset (Finset (Fin m)))
    (hF : ∀ u t, t ∈ B → |F u t| ≤ M) (hG : ∀ u t, t ∈ B → |G u t| ≤ M)
    (he : ∀ v ∈ S, ∀ t, F v t - G v t = f t) (hoff : ∀ u ∉ S, F u = G u) :
    |classSum B a F - classSum B a G| ≤ (S.card:ℝ) *
      (boxUniformity B (2^m-1) f * (Fintype.card H:ℝ)^(m+1) * M^(2^m-1)) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have h : F = G := funext fun u => hoff u (Finset.notMem_empty _)
    simp [h]
  | @insert v S hv ih =>
    let R := fun u => if u = v then G u else F u
    have hv' : R v = G v := ite_eq_left rfl
    have hu' (u) (hu : u ≠ v) : R u = F u := ite_eq_right hu
    have hR (u t) (ht : t ∈ B) : |R u t| ≤ M := by
      unfold R
      split_ifs
      · exact hG u t ht
      exact hF u t ht
    have hh := ih hR (fun u hu t => by
      rw [hu' u (by rintro rfl; contradiction)]
      exact he u (Finset.mem_insert_of_mem hu) t) (fun u hu => by
        by_cases hv₀ : u = v
        · exact hv₀.symm ▸ hv'
        rw [hu' u hv₀]
        exact hoff u (by simp [hv₀,hu]))
    have h₀ : |classSum B a F - classSum B a R| ≤
        boxUniformity B (2^m-1) f * (Fintype.card H:ℝ)^(m+1) * M^(2^m-1) := by
      rw [classSum_one (f:=f) hm a v (fun u hu => (hu' u hu).symm)
        (by rw [hv']; exact he _ (Finset.mem_insert_self ..))]
      apply corner_bound hB v (by omega) _ _ hM
      intro u t ht
      split_ifs
      · exact hF u t ht
      rw [abs_zero]
      exact hM.le
    rw [Finset.card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ (classSum B a R) _).trans (add_le_add h₀ hh)

end SarnakK.PrimeClasses.Kai
