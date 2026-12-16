module

public import SarnakK.KaiKBoxExtract
public import SarnakK.RowBridgeInverse
public import SarnakK.RowEnclosure
public import SarnakK.TimedBoxMass

/-!
# The diameter and boundary of a joint prime preimage
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

/-- A single constant suffices to bound the diameter of every prime
preimage of a cube. -/
theorem preimage_diameter (e : Coordinates K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (A : BallSupply K) (H Q : ℕ), 0 < Q →
      ∀ p ∈ A.T Q, ∀ z m n : G, p*m-z ∈ cube e H → p*n-z ∈ cube e H →
        ‖rawTime e (m-n)‖ ≤ M * (H / (Q:ℝ)) := by
  obtain ⟨T,hT⟩ := timeMul_extension e
  refine ⟨4*‖T‖+1, by linarith [norm_nonneg T], ?_⟩
  intro A H Q hQ p hp z m n hm hn
  have hp₀ : p ≠ 0 := by
    intro he
    exact (A.bounds Q p hp).1.ne_zero (by rw [he, Ideal.span_singleton_eq_bot.mpr rfl]; rfl)
  have h := dyadic_inverse_bound T hT hQ hp₀ (A.scaled Q p hp) (rawTime e (m-n))
  rw [timeMul_raw, show p*(m-n) = (p*m-z)-(p*n-z) by ring,
    map_sub (rawTime e) (p*m-z) (p*n-z)] at h
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  refine h.trans ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (cube_raw e hm) (cube_raw e hn))) (show 0 ≤ 2*‖T‖ by positivity)).trans ?_)
  linarith [Nat.cast_nonneg (α := ℝ) H]

omit [NumberField K] in
private theorem pull_region {k : ℕ} {I : Set G} (p : G) (hi : CutRegion k I) :
    CutRegion k {n | p*n ∈ I} := by
  obtain ⟨u,hu⟩ := hi
  refine ⟨fun j => pullCut p 0 (u j), ?_⟩
  intro n
  simp only [Set.mem_ofPred_eq, hu, pullCut_iff, zero_add]

theorem preimage_boundary (e : Coordinates K) {k N R : ℕ}
    {I J : Set G} (hi : CutRegion k I) (hj : CutRegion k J)
    {p q : G} {S : Finset G} (hs : ∀ n, n ∈ S ↔ p*n ∈ I ∧ q*n ∈ J)
    (hR : 0 < R) (hr : R ≤ N)
    (hne : S.Nonempty) (hdiam : ∀ m ∈ S, ∀ n ∈ S, ‖rawTime e (m-n)‖ ≤ N) :
    (S.card:ℝ) ≤ (2*(N:ℝ)+1)^dK ∧
    ∃ E : Finset G, (E.card:ℝ) ≤ 2*k*10^dK*R*(N:ℝ)^(dK-1) ∧
      ∀ n ∈ S, n ∉ E → ∀ t ∈ cube e R, n+t ∈ S := by
  obtain ⟨z,hz⟩ := hne
  constructor
  · have hc : S.card ≤ (centredBox e N).card :=
      Finset.card_le_card_of_injOn (· - z)
        (fun n hn => (raw_centred e (Nat.cast_nonneg _) _).mpr (hdiam n hn z hz))
        (fun _ _ _ _ he => sub_left_injective he)
    rw [centredBox_card,Nat.floor_natCast] at hc
    exact_mod_cast hc
  obtain ⟨E,hE,he⟩ := CutRegion.shift_error e hR hr z (pull_region p hi)
  obtain ⟨F,hF,hf⟩ := CutRegion.shift_error e hR hr z (pull_region q hj)
  refine ⟨E ∪ F,?_,?_⟩
  · have hc : ((E ∪ F).card:ℝ) ≤ (E.card:ℝ)+F.card := by
      exact_mod_cast Finset.card_union_le E F
    exact hc.trans ((add_le_add hE hF).trans_eq (by ring))
  intro n hn hbad t ht
  rw [Finset.mem_union, not_or] at hbad
  have hc (j) : |(e (n-z) j:ℝ)| ≤ N := by
    rw [← Real.norm_eq_abs]
    exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mp (hdiam n hn z hz) j
  have h0 : (0:G) ∈ cube e R := by simp [mem_cube_coords,hR]
  have a := (he n hbad.1 hc t ht 0 h0).mpr ((hs n).mp hn).1
  have b := (hf n hbad.2 hc t ht 0 h0).mpr ((hs n).mp hn).2
  rw [sub_zero] at a b
  exact (hs _).mpr ⟨a,b⟩

/-- An integral scalar dilation fits in a common undilated larger cube. -/
theorem cube_scale_mem (e : Coordinates K) {d l R : ℕ} (hd : 0 < d) (hl : d*l ≤ R)
    {t : G} (ht : t ∈ cube e l) : (d:G)*t ∈ cube e R := by
  rw [mem_cube_coords]
  intro j
  obtain ⟨h,h'⟩ := (mem_cube_coords e _ _).mp ht j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  refine ⟨by positivity, (mul_lt_mul_of_pos_left h' (Nat.cast_pos.mpr hd)).trans_le ?_⟩
  exact_mod_cast hl

end SarnakK.PrimeTransfer.MarkGraph
