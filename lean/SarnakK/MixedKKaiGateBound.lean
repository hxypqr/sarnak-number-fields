module

public import SarnakK.MixedKKaiGate

/-!
# Full-box estimate with a subbox restriction

Only one unrestricted uniformity norm occurs on the right hand side.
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


variable (e : Coordinates K) (N H : ℕ) (i j : Fin m)

theorem marked_total {R : ℝ} (b : Coordinates K) (hR : 1 ≤ ⌊R⌋₊)
    (hH : 0 < H) (f : 𝓞 K → ℝ) {M : ℝ} (hM : 0 < M)
    (hf : ∀ x ∈ centredBox b R, |f x| ≤ M) :
    let C := centredBox b R
    |∑ z ∈ cubesIn C m, gateTerm e N H i j C f z| ≤
      ((labels e N H).card:ℝ)^2 *
        (boxUniformity C (2^m-1) f * (2*(classScale R:ℝ))^(dK*(m+1)) * M^(2^m-1)) := by
  intro C
  let : Fintype (ModRing K (2*classScale R)) := @Fintype.ofFinite _
    (modRing_finite K (by unfold classScale; omega))
  have h (p q : 𝓞 K) := corner_bound (centered_embedding b R hR)
    (∅ : Finset (Fin m)) (Nat.zero_lt_of_lt i.isLt) f (marked e N H i j p q f)
    hM (fun u x hx => (marked_bound e N H i j p q f u x).trans (hf x hx))
  rw [gate_sum e N H i j C hH f]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun p _ => (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun q _ => h p q))).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,card_modRing,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat,← pow_mul,sq,mul_assoc]
  exact le_rfl

def boxRaw (B : Finset (𝓞 K)) (m : ℕ) (f : 𝓞 K → ℝ) :=
  ∑ z ∈ cubesIn B m, ∏ v, f (cubeVertex B m z v)

theorem gate_bound (hm : 2 ≤ m) {R : ℝ} (b : Coordinates K) (hR : 1 ≤ ⌊R⌋₊)
    (hH : 0 < H) (hB : centredBox e N ⊆ centredBox b R)
    (f : 𝓞 K → ℝ) {M : ℝ} (hM : 0 < M) (hf : ∀ x ∈ centredBox b R, |f x| ≤ M) :
    let C := centredBox b R
    boxRaw (centredBox e N) m f ≤
      ((shell e N H).card:ℝ)*C.card^m * M^(2^m:ℕ) +
      ((labels e N H).card:ℝ)^2 *
        (boxUniformity C (2^m-1) f * (2*(classScale R:ℝ))^(dK*(m+1)) * M^(2^m-1)) := by
  intro C
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin m)
  have h₁ := gate_error e N H i j C hH hij f hM.le hf
  have h₂ := marked_total e N H i j b hR hH f hM hf
  rw [boxRaw,← restrict_sum hB]
  exact le_trans (le_of_eq (sub_add_cancel _ _).symm)
    (add_le_add ((le_abs_self _).trans h₁) ((le_abs_self _).trans h₂))

end SarnakK.PrimeClasses.Kai
