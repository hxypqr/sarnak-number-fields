module

public import SarnakK.KaiKGramSupport

/-!
# Uniform bounds for the common lattice variable and the unit ratio

The product formula gives a polynomial bound on every embedding of
the ratio of two small nonzero integral elements. The parameter in
a balanced direction fits in a box of the complementary scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "dK" => Module.finrank ℚ K

variable {I J T : Ideal (𝓞 K)} {a b x y u ε : 𝓞 K} {L B M : ℝ} {N : ℕ}

theorem idealRadius_one (hi : I ≠ 0) : 1 ≤ idealRadius I :=
  Real.one_le_rpow (by exact_mod_cast norm_pos hi) (by positivity)

theorem Balanced.inverse (ha : Balanced L I T a) (hl : 0 < L)
    (hu : a*u = (T.absNorm:𝓞 K)*x) (φ : K →+* ℂ) (hx : ‖φ (x:K)‖ ≤ B) :
    ‖φ (u:K)‖ ≤ L^2 * B / idealRadius I := by
  have hr := idealRadius_pos ha.ne_zero
  have he : ‖φ (a:K)‖ * ‖φ (u:K)‖ = (T.absNorm:ℝ)*‖φ (x:K)‖ := by
    rw [← norm_mul,← map_mul]
    simp only [RingOfIntegers.coe_eq_algebraMap,← map_mul,hu]
    rw [map_mul,map_mul,map_natCast,map_natCast,norm_mul,Complex.norm_natCast]
  have h := (mul_le_mul_of_nonneg_right (ha.arch φ).1 (norm_nonneg (φ (u:K)))).trans
    (he.le.trans (mul_le_mul ha.bound hx (norm_nonneg _) hl.le))
  rw [div_mul_eq_mul_div,div_le_iff₀ hl] at h
  rw [le_div_iff₀ hr,mul_comm ‖φ (u:K)‖]
  exact h.trans_eq (by ring)

theorem ratio_arch (hb : 0 < B) (hn : u ≠ 0)
    (hu : ∀ φ : K →+* ℂ, ‖φ (u:K)‖ ≤ B)
    (hv : ∀ φ : K →+* ℂ, ‖φ ((ε*u:𝓞 K):K)‖ ≤ B) (φ : K →+* ℂ) :
    ‖φ (ε:K)‖ ≤ B^dK := by
  have hn' : 1 ≤ ((Ideal.span {u}).absNorm:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hn))
  have hp : 1/B^dK ≤ ‖φ (u:K)‖ / B :=
    (div_le_div_of_nonneg_right hn' (by positivity)).trans
      (norm_one_place hb hu (InfinitePlace.mk φ))
  rw [div_le_div_iff₀ (by positivity) hb,one_mul] at hp
  have h : ‖φ (ε:K)‖ * ‖φ (u:K)‖ ≤ B := by
    have hh := hv φ
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,norm_mul] at hh ⊢
    exact hh
  have hpos : 0 < ‖φ (u:K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hn))
  exact le_of_mul_le_mul_right ((h.trans hp).trans_eq (mul_comm ..)) hpos

theorem balanced_arch (e : Coordinates K) (hl : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 0 < N →
      ∀ {I T : IdlK} {a u x : 𝓞 K}, Balanced L I T a → x ∈ centredBox e N →
      a*u = (T.absNorm:𝓞 K)*x →
        u ∈ centredBox e (C*N/idealRadius I) ∧ ∀ φ : K →+* ℂ, ‖φ (u:K)‖ ≤ C*N := by
  obtain ⟨M,hm,hM⟩ := centred_embedding_cap e
  obtain ⟨D,hd,hD⟩ := coordinates_cap e
  let B := L^2*M
  have hp := zero_lt_one.trans_le hl
  have hb : 0 < B := by unfold B; positivity
  let C := max 1 (max B (D*B))
  refine ⟨C,le_max_left _ _,?_⟩
  intro n hn I T a u x ha hx hu
  have hr := idealRadius_pos ha.ne_zero
  have h (φ : K →+* ℂ) : ‖φ (u:K)‖ ≤ B*n / idealRadius I := by
    unfold B
    rw [mul_assoc]
    exact ha.inverse hp hu φ (hM n (by positivity) x hx φ)
  refine ⟨?_,fun φ => (h φ).trans ((div_le_self (by positivity) (idealRadius_one ha.ne_zero)).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)))⟩
  have hc : D*(B*n / idealRadius I) ≤ C*n / idealRadius I := by
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Nat.cast_nonneg _)) hr.le
  rw [mem_centredBox]
  exact fun i => ((mem_centredBox _ _ _).mp (hD (by positivity) u h) i).trans (Nat.floor_mono hc)

end SarnakK.PrimeClasses.Kai.Vaughan
