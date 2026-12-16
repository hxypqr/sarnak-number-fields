module

public import SarnakK.MixedKKaiPins

/-!
# Bounding the error of the coarse restriction by a boundary strip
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


variable (e : Coordinates K) (N H : ℕ) (i j : Fin m) (C : Finset (𝓞 K))

def shell := centredBox e (↑(N+4*H):ℝ) \ centredBox e N

omit [NumberField K] in
theorem shell_count (E : Finset (𝓞 K)) (m : ℕ) :
    ((cubesIn C m).filter fun z => (z.1:𝓞 K) ∈ E).card ≤ E.card * C.card^m := by
  have h : ((cubesIn C m).filter fun z => (z.1:𝓞 K) ∈ E).card ≤
      (E ×ˢ (Finset.univ : Finset (Fin m → C))).card := by
    apply Finset.card_le_card_of_injOn (fun z => ((z.1:𝓞 K),z.2))
    · intro z hz
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hz).2,Finset.mem_univ _⟩
    intro z _ y _ hzy
    exact Prod.ext (Subtype.ext (Prod.mk.inj hzy).1) (Prod.mk.inj hzy).2
  simpa [Fintype.card_fun] using h

def gateTerm (f : 𝓞 K → ℝ) (z : C × (Fin m → C)) :=
  f z.1 * (if nearFace e N H i j (cubeVertex C m z) then other e N f (cubeVertex C m z) else 0)

theorem gate_sum (hH : 0 < H) (f : 𝓞 K → ℝ) :
    (∑ z ∈ cubesIn C m, gateTerm e N H i j C f z) =
      ∑ p ∈ labels e N H, ∑ q ∈ labels e N H, cornerSum C ∅ f (marked e N H i j p q f) := by
  simp only [gateTerm,← marked_sum e N H i j hH f,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  simp only [cornerSum,empty_origin]

theorem gate_term_error (hH : 0 < H) (hij : i ≠ j)
    (f : 𝓞 K → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ C, |f x| ≤ M)
    (z : C × (Fin m → C)) (hz : z ∈ cubesIn C m) :
    |(∏ v, restrictBox (centredBox e N) f (cubeVertex C m z v)) -
      gateTerm e N H i j C f z| ≤
      if (z.1:𝓞 K) ∈ shell e N H then M^(2^m:ℕ) else 0 := by
  let X := cubeVertex C m z
  have hO : |other e N f X| ≤ M^(2^m-1) := by
    rw [other,Finset.abs_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun v _ => (show |restrictBox (centredBox e N) f (X v)| ≤ M from ?_))) ?_
    swap
    · simp [Finset.prod_const,Fintype.card_finset]
    unfold restrictBox
    split
    · exact hf _ ((Finset.mem_filter.mp hz).2 v)
    rw [abs_zero]
    exact hM
  have hgate := face_bounds e N H i j hH hij C z
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : Finset (Fin m))),empty_origin]
  change |restrictBox (centredBox e N) f z.1 * other e N f X -
    f z.1 * (if nearFace e N H i j X then other e N f X else 0)| ≤ _
  by_cases hb : (z.1:𝓞 K) ∈ centredBox e N
  · rw [restrictBox,ite_eq_left hb,ite_eq_left (hgate.1 hb),sub_self,abs_zero]
    split <;> positivity
  rw [restrictBox,ite_eq_right hb,zero_mul,zero_sub,abs_neg]
  by_cases hg : nearFace e N H i j X
  · have hs : (z.1:𝓞 K) ∈ shell e N H := Finset.mem_sdiff.mpr ⟨hgate.2 hg,hb⟩
    rw [ite_eq_left hg,ite_eq_left hs,abs_mul]
    refine (mul_le_mul (hf _ z.1.property) hO (abs_nonneg _) hM).trans ?_
    rw [← pow_succ',Nat.sub_add_cancel (by positivity : 0 < (2:ℕ)^m)]
  rw [ite_eq_right hg,mul_zero,abs_zero]
  split <;> positivity

theorem gate_error (hH : 0 < H) (hij : i ≠ j)
    (f : 𝓞 K → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ C, |f x| ≤ M) :
    |(∑ z ∈ cubesIn C m, ∏ v, restrictBox (centredBox e N) f (cubeVertex C m z v)) -
      (∑ z ∈ cubesIn C m, gateTerm e N H i j C f z)| ≤
        ((shell e N H).card:ℝ)*C.card^m * M^(2^m:ℕ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (gate_term_error e N H i j C hH hij f hM hf)).trans ?_)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell_count C (shell e N H) m)
    (by positivity)

end SarnakK.PrimeClasses.Kai
