module

public import SarnakK.RaisingBridgeLocalWindows

/-!
# Uniform boundary count in a centred box

The exceptional layer has relative thickness at most a constant times
the relative shift plus the reciprocal lattice side.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MarkWave OrdinaryLaw Frequency
local notation "J" => Fin (Module.finrank ℚ K)

set_option maxHeartbeats 850000 in
theorem cut_region_boundary (e : Coordinates K) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ H η : ℝ, 1 ≤ H → 0 ≤ η → η ≤ 1 →
      ∀ k : ℕ, ∀ z : 𝓞 K, ∀ I : Set (𝓞 K), CutRegion k I →
      (∀ n ∈ I, n-z ∈ centredBox e (B*H)) →
      ∃ E : Finset (𝓞 K), (E.card:ℝ) ≤ C*k*(η+H⁻¹)*H^dK ∧
        ∀ n ∉ E, ∀ y, ‖arch K y - arch K n‖ ≤ η*H → (n ∈ I ↔ y ∈ I) := by
  obtain ⟨A,hA,ha⟩ := displacement_cube e
  refine ⟨10^dK*(A+1)*(B+A+1)^(dK-1),by positivity,?_⟩
  intro H η hH hη hη' k z I hi hz
  have hH' := zero_lt_one.trans_le hH
  let R := ⌊A*(η*H)⌋₊+1
  let N := ⌊(B+A)*H⌋₊+1
  have hsmall : A*(η*H) ≤ A*H :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hH'.le hη') hA.le
  have hRN : R ≤ N := Nat.succ_le_succ (Nat.floor_mono
    (hsmall.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hH'.le)))
  obtain ⟨E,hE,hs⟩ := hi.shift_error e (Nat.succ_pos _) hRN z
  refine ⟨E,hE.trans ?_,?_⟩
  · have hd : 1 ≤ dK := Module.finrank_pos
    have hR : (R:ℝ) ≤ (A+1)*(η+H⁻¹)*H := by
      unfold R
      rw [Nat.cast_add,Nat.cast_one,mul_assoc (A+1),add_mul η,inv_mul_cancel₀ hH'.ne']
      have ht := Nat.floor_le (by positivity : 0 ≤ A*(η*H))
      nlinarith only [ht,hA,mul_nonneg hη hH'.le]
    have hN : (N:ℝ) ≤ (B+A+1)*H := by
      unfold N
      rw [Nat.cast_add,Nat.cast_one,add_mul (B+A),one_mul]
      exact add_le_add (Nat.floor_le (by positivity)) hH
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity))
      (pow_le_pow_left₀ (by positivity) hN (dK-1)) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow,show H^dK = H^(dK-1)*H by rw [← pow_succ,Nat.sub_add_cancel hd]]
    ring
  intro n hn y hy
  by_contra hc
  obtain ⟨hb,a,haa,b,hbb,he⟩ := ha (η*H) (by positivity) n y hy
  have hN : (B+A)*H ≤ N := by
    simpa [N] using (Nat.lt_floor_add_one ((B+A)*H)).le
  have hx (j : J) : |(e (n-z) j : ℝ)| ≤ N := by
    refine le_trans ?_ hN
    rw [add_mul]
    by_cases h : n ∈ I
    · exact ((box_le_iff e (by positivity) _).mp (hz n h) j).trans
        (le_add_of_nonneg_right (by positivity))
    have h' : y ∈ I := by by_contra h'; exact hc (iff_of_false h h')
    have hm := (box_le_iff e (by positivity) _).mp (hz y h') j
    rw [show n-z = (y-z)-(y-n) by abel,map_sub,Pi.sub_apply,Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add hm ((hb j).trans hsmall))
  have ht := (hs n hn hx a haa b hbb).symm
  rw [show n+a-b = y by linear_combination -he] at ht
  exact hc ht

theorem cut_windows_boundary (e : Coordinates K) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H η L X c : ℝ}, 1 ≤ H → 0 ≤ η → η ≤ 1 →
      ∀ {ι : Type} [Fintype ι] {k : ℕ} {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)},
      CutWindows e x I L X H B c k →
      ∃ E : Finset (𝓞 K),
        (E.card:ℝ) ≤ C*k*(η+H⁻¹)*((Fintype.card ι:ℝ)*H^dK) ∧
        ∀ n ∉ E, ∀ y, ‖arch K y - arch K n‖ ≤ η*H → ∀ i, (n ∈ I i ↔ y ∈ I i) := by
  obtain ⟨C,hC,h⟩ := cut_region_boundary e hB
  refine ⟨C,hC,?_⟩
  intro H η L X c hH hη hη' ι inst k x I w
  choose E hE hstable using fun i => h H η hH hη hη' k (x i) (I i) (w.region i) (w.sites i)
  refine ⟨Finset.univ.biUnion E,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (fun i _ => hE i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  intro n hn y hy i
  exact hstable i n (fun h => hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩)) y hy

end SarnakK.PrimeTransfer
