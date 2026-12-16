module

public import SarnakK.RowsKDensity
public import SarnakK.MixedKScalar
public import SarnakK.PlaneKCoord

/-!
# Common control for a single coordinate on the retained vertices
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
open Overlap OrdinaryLaw MarkGraph Filter Flatten
variable {Z P S : Finset (𝓞 K)} {E G H : Arcs Z P}

variable {e : Coordinates K} {r b m n p q : ℕ} {A : Stage e r} {i : Fin r}
    {X T U : ℝ} {D : ℕ} {x : 𝓞 K} {W : Fin (Module.finrank ℚ K) → ℝ}

def RowFit (A : Stage e r) (i : Fin r) (x : 𝓞 K) (a : ℕ) (W : J → ℝ)
    (T U L B : ℝ) : Prop :=
  ∃ Q : (J → ℝ) → ℝ, IntFn A.d Q ∧
    (∃ P : MvPolynomial J ℝ, P.totalDegree ≤ A.d ∧ (∀ j, |P.coeff j| ≤ L) ∧
      ∀ t, (a:ℝ)*(A.g x t).1 i - Q t = MvPolynomial.eval t P) ∧
    ∀ u, ‖u‖ ≤ U →
      |(a:ℝ)*(A.g x (chartTime e x T u)).1 i - Q (chartTime e x T u) -
        MixedCentral.pair W u| ≤ B

def Aligned (A : Stage e r) (S : Finset (𝓞 K)) (b : ℕ)
    (T U X : ℝ) (D p : ℕ) (i : Fin r) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ D^p ∧ ∃ W : J → ℝ, ‖W‖ ≤ X^p ∧
    ∀ x ∈ S, RowFit A i x (m*b) W T U (X^p) ((D:ℝ)^p)

theorem RowFit.mono {L B L' B' : ℝ} (h : RowFit A i x m W T U L B)
    (hl : L ≤ L') (hb : B ≤ B') : RowFit A i x m W T U L' B' := by
  obtain ⟨Q,hQ,⟨P,hd,hc,he⟩,hu⟩ := h
  exact ⟨Q,hQ,⟨P,hd,fun j => (hc j).trans hl,he⟩,fun u hv => (hu u hv).trans hb⟩

theorem Aligned.mono {S' : Finset (𝓞 K)} (h : Aligned A S b T U X D p i)
    (hs : S' ⊆ S) (hD : 0 < D) (hX : 1 ≤ X) (hp : p ≤ q) :
    Aligned A S' b T U X D q i := by
  obtain ⟨m,hm,hm',W,hw,he⟩ := h
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hl := pow_le_pow_right₀ hX hp
  exact ⟨m,hm,hm'.trans (Nat.pow_le_pow_right hD hp),W,hw.trans hl,
    fun x hx => (he x (hs hx)).mono hl (pow_le_pow_right₀ hd hp)⟩

theorem RowFit.scale {L B : ℝ} (h : RowFit A i x m W T U L B) (c : ℕ) :
    RowFit A i x (c*m) ((c:ℝ) • W) T U ((c:ℝ)*L) ((c:ℝ)*B) := by
  obtain ⟨Q,hQ,⟨P,hd,hc,he⟩,hu⟩ := h
  refine ⟨fun t => (c:ℝ)*Q t,?_,⟨MvPolynomial.C (c:ℝ)*P,?_,?_,?_⟩,?_⟩
  · simpa only [Int.cast_natCast,zero_add] using (IntFn.const 0 (c:ℤ)).mul hQ
  · exact (MvPolynomial.totalDegree_mul ..).trans
      (by rw [MvPolynomial.totalDegree_C,zero_add]; exact hd)
  · intro a
    rw [MvPolynomial.coeff_C_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hc a) (by positivity)
  · intro t
    rw [map_mul,MvPolynomial.eval_C,← he,Nat.cast_mul]
    ring
  · intro u hv
    have hp : MixedCentral.pair ((c:ℝ) • W) u = (c:ℝ) * MixedCentral.pair W u := by
      simp [MixedCentral.pair,Finset.mul_sum,mul_assoc]
    rw [hp,Nat.cast_mul,mul_assoc,← mul_sub,← mul_sub,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hu _ hv) (by positivity)

end SarnakK.PrimeTransfer.ArchPeriod
