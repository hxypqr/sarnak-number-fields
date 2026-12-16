module

public import SarnakK.DyadicMass
public import SarnakK.DyadicDisjoint
public import SarnakK.SmallMarkTransfer

/-!
# A positive transferred correlation for two growing dyadic prime families

Choose both intervals of exponents after the tolerances. Their endpoints
may vary along any subpower sequence satisfying the indicated separation.
The first mark is lowered on one selected dyadic scale. The second mark
is a normalized divisor count on the later interval.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def dyadicRange (T : ℕ → Finset (𝓞 K)) (D a : ℕ) : Finset (𝓞 K) :=
  (Finset.Ico a (D*a)).biUnion (fun i => T (2^i))

private theorem dyadic_height {X : ℕ → ℝ} {b : ℕ → ℕ}
    (hb : Tendsto b atTop atTop) (hs : Subpower (fun j => 2 ^ b j) X)
    {c : ℝ} (hc : 0 < c) (D d : ℕ) :
    ∀ᶠ j in atTop, ∃ M : ℝ, 1 ≤ M ∧ M ^ 2 ≤ c * X j ∧
      ∀ i : ℕ, i ≤ D * b j → (5/4 : ℝ) * ((2 ^ i : ℕ) : ℝ) ^ d ≤ M := by
  let k := D*d + 1
  have ht : Tendsto (fun j => (2 : ℝ) ^ b j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hb
  filter_upwards [ht.eventually (eventually_ge_atTop (5/4 : ℝ)),
    ht.eventually (eventually_ge_atTop (1/c)),hs (k*2 + 1)] with j hv hu hx
  let Y := (2 : ℝ) ^ b j
  have hY : 1 ≤ Y := (show (1 : ℝ) ≤ 5/4 by norm_num).trans hv
  have hy : 1 ≤ c * Y := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hu
  have hx' : Y ^ (k*2 + 1) ≤ X j := by
    unfold Y
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hx
  refine ⟨Y ^ k,one_le_pow₀ hY,?_,?_⟩
  · calc
      _ ≤ (Y ^ k) ^ 2 * (c * Y) := le_mul_of_one_le_right (sq_nonneg _) hy
      _ = c * Y ^ (k*2 + 1) := by rw [pow_succ Y (k*2),pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx' hc.le
  · intro i hi
    have hp : ((2 ^ i : ℕ) : ℝ) ≤ Y ^ D := by
      unfold Y
      rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm (b j)]
      exact pow_le_pow_right₀ (by norm_num) hi
    unfold k
    rw [pow_succ',pow_mul]
    exact mul_le_mul hv (pow_le_pow_left₀ (Nat.cast_nonneg _) hp d)
      (by positivity) (zero_le_one.trans hY)

theorem subpower_div_dyadic {N : ℕ → ℕ} {X : ℕ → ℝ}
    (ht : Tendsto N atTop atTop) (hs : Subpower N X) :
    Tendsto (fun j => X j / (N j : ℝ)) atTop atTop ∧
    Subpower N (fun j => X j / (N j : ℝ)) := by
  have h : Subpower N (fun j => X j / (N j : ℝ)) := by
    intro k
    filter_upwards [ht.eventually (eventually_gt_atTop 0),hs (k+1)] with j hn hj
    rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < N j), ← pow_succ]
    exact hj
  refine ⟨?_,h⟩
  have hu : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  apply tendsto_atTop.2
  intro r
  filter_upwards [hu.eventually (eventually_ge_atTop r),h 1] with j hr hj
  rw [pow_one] at hj
  exact hr.trans hj

private theorem density_transfer {ρ δ L X H B ε v : ℝ} {d : ℕ}
    (hr : 0 < ρ) (hL : 0 < L) (hX : 0 < X)
    (he : 2 * ε * B + ε ^ 2 ≤ ρ * δ / (4 * L ^ d))
    (hd : δ * X ^ d ≤ H)
    (hh : ρ / 2 * H ≤ (L * X) ^ d * (v + (2 * ε * B + ε ^ 2))) :
    ρ * δ / (4 * L ^ d) ≤ v := by
  have ha := (mul_le_mul_of_nonneg_left hd (half_pos hr).le).trans hh
  rw [mul_pow] at ha
  have hb : ρ * δ / (4 * L ^ d) * 2 ≤ v + (2 * ε * B + ε ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * L ^ d)]
    apply le_of_mul_le_mul_right _ (pow_pos hX d)
    linarith only [ha]
  linarith only [he,hb]

set_option maxHeartbeats 1600000 in
theorem dyadic_mark_transfer (e : Coordinates K) (T : ℕ → Finset (𝓞 K))
    (hT : MitsuiLower T id atTop)
    (hi : ∀ n, Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑(T n))
    (hp : ∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
      (Ideal.absNorm (Ideal.span {p}) : ℝ) ∈ Set.Icc (3/4 * (n : ℝ)^dK) (5/4 * (n : ℝ)^dK))
    {L : ℝ} (hL : 1 < L) {H : ℕ → ℕ} {X : ℕ → ℝ} (hh : Tendsto H atTop atTop)
    (hx : Tendsto X atTop atTop) (hs : Subpower H X) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ C : ℕ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∃ D : ℕ, 1 < D ∧ ∀ a b : ℕ → ℕ,
      Tendsto a atTop atTop → Tendsto b atTop atTop →
      (∀ᶠ j in atTop, D * a j ≤ b j) → Subpower (fun j => 2 ^ b j) X →
      ∀ᶠ j in atTop, ∀ A : Finset (𝓞 K), A ⊆ annulus K L (X j) →
      SeparatedCentres A (C * H j) → δ * X j ^ dK ≤ (H j : ℝ) ^ dK * A.card →
      ∀ S : Set (𝓞 K → ℂ), ∀ w : ↥A → AdmissibleTests S,
      (∀ y : ↥A, ρ ≤ testCorrelation e (H j) y.val (w y).val) →
      ∃ i ∈ Finset.Ico (a j) (D * a j), ∃ F : 𝓞 K → ℂ,
        (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n ∉ annulus K (2 * L) (X j), F n = 0) ∧
        (∀ r ≤ H j, ∀ z : 𝓞 K, (∀ t ∈ cube e r, F (z+t) = 0) ∨
          ∃ (y : ↥A) (c : ℂ), ‖c‖ = 1 ∧ ∀ t ∈ cube e r, F (z+t) =
            if z+t-y.val ∈ cube e (H j) then c * (w y).val (z+t-y.val) else 0) ∧
        (∀ n, ‖lower (T (2^i)) F n‖ ≤ 1) ∧
        (∀ n, (∀ p ∈ T (2^i), p*n ∉ annulus K (2 * L) (X j)) → lower (T (2^i)) F n = 0) ∧
        (∀ Z : ℝ, X j / ((2 ^ b j : ℕ) : ℝ) ≤ Z →
          harmonicMoment (annulus K (4 * L) Z)
            (fun n => orderedMass (dyadicRange T D (b j)) 1 n - 1) ≤ η ^ 2) ∧
        ρ * δ / (4 * L ^ dK) ≤
          (harmonic (preimages (T (2^i)) (annulus K (2 * L) (X j)))
            (level (T (2^i)) (orderedMass (dyadicRange T D (b j)) 1) 0)
            (lower (T (2^i)) F)).re := by
  have hL' := zero_lt_one.trans hL
  obtain ⟨B,hB,C,hC,h⟩ := small_mark_transfer (ι := ℕ) e hL hh hx hs hr
  refine ⟨C,hC,fun δ hd η hη => ?_⟩
  let v := ρ * δ / (4 * L ^ dK)
  have hv : 0 < v := by unfold v; positivity
  let ε := min 1 (v / (2 * B + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : 2 * ε * B + ε ^ 2 ≤ v := by
    have hs' : ε * (2 * B + 1) ≤ v :=
      (le_div_iff₀ (by positivity : 0 < 2 * B + 1)).mp (min_le_right _ _)
    have he' : ε ^ 2 ≤ ε := by
      rw [sq]
      exact mul_le_of_le_one_right hε.le (min_le_left _ _)
    linarith
  obtain ⟨c₁,hc₁,hsmall⟩ := h ε hε
  obtain ⟨c₂,hc₂,hvar⟩ := annulus_mark_square e (L := 4 * L) (by linarith) hη
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hvar
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hc₁' : c ≤ c₁ := min_le_left _ _
  have hc₂' : c ≤ c₂ := min_le_right _ _
  have hprime (n : ℕ) (p : 𝓞 K) (hpn : p ∈ T n) :
      Prime (Ideal.span {p}) ∧ ‖normN p‖ ≤ 5/4 * (n : ℝ)^dK := by
    rw [normN,Complex.norm_natCast]
    exact ⟨(hp n p hpn).1,(hp n p hpn).2.2⟩
  obtain ⟨D,hD,hinterval⟩ := hT.dyadic_mass_interval (by norm_num : (0:ℝ) < 5/4)
    hprime (inv_pos.mpr hc)
  obtain ⟨_,_,hpiece⟩ := hT.dyadic_mass (by norm_num : (0:ℝ) < 5/4) hprime
  obtain ⟨N,hN⟩ := eventually_atTop.1 hpiece
  refine ⟨D,hD,?_⟩
  intro a b ha hb hab hslow
  have hb' : Tendsto (fun j => (2:ℕ) ^ b j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hb
  obtain ⟨ht,hsub⟩ := subpower_div_dyadic hb' hslow
  filter_upwards [ht.eventually (eventually_ge_atTop Y),hsmall,ha.eventually hinterval,hb.eventually hinterval,
    ha.eventually (eventually_ge_atTop N),ha.eventually (eventually_gt_atTop 0),
    hab,dyadic_height hb hsub hc D dK,hx.eventually (eventually_gt_atTop 0)]
    with j hYj hj hI hJ hN' ha' hjab hm hX
  intro A hA hsep hden S w hw
  obtain ⟨M,hM,hcut,hbound⟩ := hm
  have hlow : 0 ≤ X j / ((2 ^ b j : ℕ) : ℝ) := by positivity
  have hle : X j / ((2 ^ b j : ℕ) : ℝ) ≤ X j :=
    div_le_self hX.le (by exact_mod_cast (show 1 ≤ (2:ℕ) ^ b j from
      Nat.succ_le_of_lt (by positivity)))
  have hcut₁ : M ^ 2 ≤ c₁ * X j :=
    hcut.trans (mul_le_mul hc₁' hle hlow hc₁.le)
  let I := Finset.Ico (a j) (D * a j)
  let J := Finset.Ico (b j) (D * b j)
  let P := fun i : ℕ => T (2^i)
  let Q := J.biUnion P
  have hne : I.Nonempty := Finset.nonempty_Ico.mpr
    (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hD ha')
  have hIJ : Disjoint I J := Finset.disjoint_left.mpr fun i hi' hj' =>
    (Finset.mem_Ico.mp hi').2.not_ge (hjab.trans (Finset.mem_Ico.mp hj').1)
  have hnorm (R : Finset ℕ) (hR : ∀ i ∈ R, i ≤ D * b j) :
      ∀ p ∈ R.biUnion P, ‖normN p‖ ≤ M := by
    intro p hmem
    obtain ⟨i,hri,hpi⟩ := Finset.mem_biUnion.mp hmem
    exact (hprime _ p hpi).2.trans (hbound i (hR i hri))
  have hI' : c⁻¹ ≤ realMass (I.biUnion P) := hI.trans_eq (dyadic_realMass T hi hp I).symm
  have hJ' : c⁻¹ ≤ realMass Q := hJ.trans_eq (dyadic_realMass T hi hp J).symm
  have hq := (inv_pos.mpr hc).trans_le hJ'
  have hq' : (realMass Q)⁻¹ ≤ c := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hc) hJ'
  have hsum : ∑ p ∈ Q, (realMass Q)⁻¹ / ‖normN p‖ = 1 := by
    calc
      _ = (realMass Q)⁻¹ * (∑ p ∈ Q, 1 / ‖normN p‖) := by
        rw [Finset.mul_sum]
        simp only [← mul_div_assoc, mul_one]
      _ = _ := inv_mul_cancel₀ hq.ne'
  have hdb : b j ≤ D * b j := Nat.le_mul_of_pos_left _ (by omega)
  have hmass : c₁⁻¹ ≤ realMass (I.biUnion P) := by
    have ht' : c₁⁻¹ ≤ c⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hc hc₁'
    exact ht'.trans hI'
  obtain ⟨i,hi',u,F,hu,hf,hfout,hlocal,hlo,hzero,hl⟩ :=
    hj hM hcut₁ A hA hsep S w hw I P hne
      (fun i hi' => (hN i (hN'.trans (Finset.mem_Ico.mp hi').1)).1)
      (dyadic_pairwise T hi hp I) (dyadic_prime T hp I)
      Q (fun _ => (realMass Q)⁻¹) (dyadic_prime T hp J) (dyadic_ideal_disjoint T hi hp I J hIJ)
      (dyadic_injOn T hi hp I) (dyadic_injOn T hi hp J)
      (hnorm I (fun _ h => (Finset.mem_Ico.mp h).2.le.trans (hjab.trans hdb)))
      (hnorm J (fun _ h => (Finset.mem_Ico.mp h).2.le))
      hmass
      (fun _ _ => (inv_pos.mpr hq).le) (fun _ _ => hq'.trans hc₁') hsum
  refine ⟨i,hi',F,hf,hfout,?_,hlo,hzero,?_,?_⟩
  · intro r hr' z
    rcases hlocal r hr' z with ht|⟨y,hy⟩
    · exact Or.inl ht
    · exact Or.inr ⟨y,u y,hu y,hy⟩
  · intro Z hZ
    rw [orderedMass_one_eq_weightedMark (dyadicRange T D (b j))]
    exact hY Z (hYj.trans hZ) hM (hcut.trans (mul_le_mul hc₂' hZ hlow hc₂.le))
      Q (fun _ => (realMass Q)⁻¹) (dyadic_prime T hp J) (dyadic_injOn T hi hp J)
      (hnorm J (fun _ h => (Finset.mem_Ico.mp h).2.le))
      (fun _ _ => (inv_pos.mpr hq).le) (fun _ _ => hq'.trans hc₂') hsum
  · rw [orderedMass_one_eq_weightedMark (dyadicRange T D (b j))]
    exact density_transfer hr hL' hX he hden hl

end SarnakK.PrimeTransfer
