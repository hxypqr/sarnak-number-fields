module

public import SarnakK.MarkWaveDensity

/-!
# The volume factor for every row on every level

The packing threshold depends on the fixed integral coordinates.
It is uniform in the cell, the prime supply and the tower height.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem row_volume (e : Coordinates K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i →
      ∀ {A : BallSupply K} {ξ c : ℝ} {P : Finset (𝓞 K)}
      [∀ d, Fintype (PrimeAlphabet P d)], A.Cell i ξ c P →
      ∀ N : ℕ, 2^i ≤ N → ∀ (d : ↥P) (r : PrimeAlphabet P d),
        (Fintype.card (PrimeAlphabet P d) : ℝ) * size (cubeClasses e P N) d r ≤
          C * Fintype.card ↥(cube e N) := by
  obtain ⟨C,hC,hp⟩ := coset_packing e
  obtain ⟨i₀,h₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hp)
  refine ⟨2+C,by linarith only [hC],i₀,?_⟩
  intro i hi A ξ c P _ H N hN d r
  let V := Slice (cubeClasses e P N) d r
  let v : V → 𝓞 K := fun x => x.val.val
  let I := Ideal.span {d.val}
  have hI : I ≠ ⊥ := (H.prime _ d.property).ne_zero
  have hm : 0 < (Ideal.absNorm I : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hi' : i₀ ≤ N := hi.trans (Nat.lt_two_pow_self.le.trans hN)
  have ht := h₀ N hi' v (Subtype.val_injective.comp Subtype.val_injective)
    (fun x y => cube_diameter_bound e N x.val y.val) I hI Finset.univ
    (fun x _ y _ => Ideal.Quotient.eq.mp (x.property.trans y.property.symm))
  rw [Finset.card_univ] at ht
  have hh : (Ideal.absNorm I : ℝ) ≤ 2 * (N : ℝ)^dK := by
    have hn : ((2^i:ℕ):ℝ)^dK ≤ (N:ℝ)^dK := by exact_mod_cast Nat.pow_le_pow_left hN dK
    exact (A.bounds _ _ (H.1 d.property)).2.2.trans
      (mul_le_mul (by norm_num) hn (by positivity) (by norm_num))
  rw [ideal_quotient_card,Fintype.card_coe,card_cube,Nat.cast_pow,add_mul]
  refine (mul_le_mul_of_nonneg_left ht hm.le).trans ?_
  rw [mul_add,mul_one,mul_div_cancel₀ _ hm.ne']
  exact add_le_add hh le_rfl

theorem all_rows (e : Coordinates K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i →
      ∀ {A : BallSupply K} {ξ c : ℝ} {P : Finset (𝓞 K)}
      [∀ d, Fintype (PrimeAlphabet P d)], A.Cell i ξ c P → 0 < c →
      ∀ N : ℕ, 2^i ≤ N →
        Dominates (cubeClasses e P N) (fun d => primeWeight P d.val) (ratio K i) (C*c⁻¹) := by
  obtain ⟨C,hC,i₀,h₀⟩ := row_volume e
  refine ⟨2*C,by linarith only [hC],i₀,?_⟩
  intro i hi A ξ c P _ H hc N hN
  rw [mul_right_comm]
  exact dominant_rows (fun d => primeWeight_nonneg P d.val) (cell_weight H hc)
    (h₀ i hi H N hN)

end SarnakK.PrimeTransfer.MarkWave
