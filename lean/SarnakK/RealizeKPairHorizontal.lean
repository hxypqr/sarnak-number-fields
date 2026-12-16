module

public import SarnakK.RealizeKPairInteger

/-!
# A polynomial-height horizontal form whenever the projection is proper

The first missing prefix character is scaled to an integral horizontal
polynomial. Its degree is at most s, independently of the dimension
and the rational height of the subgroup plane.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev KernelGrowth NumberField
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p : Presentation}
    {M : Realization p} {s D b : ℕ} {j : Fin p.dim}

def gridPower (s b : ℕ) := (b + logPower s) + 1

theorem initial_grid (h : Good M s D) (ht : sampleThreshold s ≤ D) (hn : p.dim ≤ D)
    {z : Set.Iic j → ℤ} (hz : ∀ i, (z i).natAbs ≤ D^b)
    (v : Space p.dim) (hv : ∀ i, ∃ n : ℕ, n ≤ s ∧ v i = n) :
    IntegerSize D (gridPower s b) (sampleDen s * initialForm h.size z (M.law.coord.symm v)) := by
  let x := M.law.coord.symm v
  have he : M.law.coord x = v := M.law.coord.apply_symm_apply _
  have hx : x ∈ M.lattice := by
    apply (h.size.integral _).mpr
    intro l
    obtain ⟨n,_,h'⟩ := hv l
    exact ⟨n,by simp [he,h']⟩
  have hb : ‖M.law.coord x‖ ≤ D := by
    rw [he]
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro l
    obtain ⟨n,hle,h'⟩ := hv l
    rw [h',Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle.trans (Nat.le_of_succ_le h.degree)
  have hi : Fintype.card (Set.Iic j) ≤ p.dim := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : Set.Iic j → Fin p.dim) Subtype.val_injective
  rw [initialForm,Finset.mul_sum]
  refine IntegerSize.sum _ (by rw [Finset.card_univ]; exact hi.trans hn) _ ?_
  intro i _
  rw [mul_left_comm]
  exact (IntegerSize.of_abs (hz i)).mul (log_grid h ht hb hx _)

def formPower (r s b : ℕ) :=
  gridPower s b * 2 * HorizontalForm.clearExponent r s

theorem Obstruction.horizontal (e : Coordinates K) {G : Type} [Group G] {π : G →* M.G}
    (h : Good M s D) (ht : sampleThreshold s ≤ D) (hn : p.dim ≤ D)
    (hc : (integer_height (Fin p.dim) s).choose ≤ D) (ho : Obstruction h.size (D^b) π) :
    ∃ w : HorizontalForm M s (D^formPower p.dim s b), ∀ t, w.value (π t) = 0 := by
  obtain ⟨j,z,hz,⟨x,hx⟩,ha,hπ⟩ := ho
  let χ : M.G → ℝ := fun y => (sampleDen s:ℝ) * initialForm h.size z y
  have ha' (x y) : χ (x*y) = χ x + χ y := by simp only [χ,ha,mul_add]
  have hn' : ∃ y, χ y ≠ 0 :=
    ⟨x,mul_ne_zero (Nat.cast_ne_zero.mpr (sampleDen_pos s).ne') hx⟩
  obtain ⟨P,hP,hP'⟩ := initial_polynomial e h.size z (sampleDen s)
  have hD : D ≤ D^gridPower s b := Nat.le_self_pow (by unfold gridPower; omega) _
  have h₀ : 1 ≤ D := le_trans (by decide) h.two
  have hi (v : Space p.dim) (hv : ∀ i, ∃ n : ℕ, n ≤ s ∧ v i = n) :
      ∃ z : ℤ, χ (M.law.coord.symm v) = z ∧ |(z:ℝ)| ≤ (D^gridPower s b:ℕ) := by
    rw [Nat.cast_pow]
    exact initial_grid h ht hn hz v hv
  obtain ⟨c,w,_,_,hw⟩ := HorizontalForm.of_grid ha' hn' hP hP' (h₀.trans hD) (hc.trans hD) hi
  rw [formPower,pow_mul D _ (HorizontalForm.clearExponent _ _),pow_mul D _ 2]
  exact ⟨w,fun t => by rw [hw]; simp only [χ,hπ,mul_zero]⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
