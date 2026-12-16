module

public import SarnakK.RowSignVertical
public import SarnakK.LatticeLift
public import SarnakK.BallEnclosure

/-!
# A uniform residue modulus for variable integral slopes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open NumberField
variable {K ι : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

private theorem int_unit {q : ℕ} (hq : q.Prime) (c : ℤ)
    (hc : c ≠ 0) (hs : c.natAbs^dK < q) : IsUnit (reduceMod K q (c : 𝓞 K)) := by
  have hn := Int.natAbs_ne_zero.mpr hc
  have hu : IsUnit (reduceMod K q (c.natAbs : 𝓞 K)) :=
    isUnit_reduceMod (by exact_mod_cast hn) hq (by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
      exact hs)
  rcases le_total 0 c with h|h
  · rw [show c = (c.natAbs:ℤ) by omega,Int.cast_natCast]
    exact hu
  rw [show c = -(c.natAbs:ℤ) by omega,Int.cast_neg,Int.cast_natCast,map_neg]
  exact hu.neg

private theorem wide_box (e : Coordinates K) (T : Finset (𝓞 K)) {H q : ℕ}
    (hq : 4 * H ≤ q) (hT : ∀ x ∈ T, ∀ i, (e x i).natAbs < H) :
    PreservesDiff T (reduceMod K q).toAddMonoidHom := by
  refine preservesDiff_of_bound e T (fun _ => -(H : ℤ)) (H := 2 * H) (by omega) ?_
  intro x hx i
  have := hT x hx i
  omega

/-- The coefficient of the normalized volume. It only has polynomial
growth in the slope bound for fixed degree. -/
def slopeVolume (d a R : ℕ) : ℕ := ((8*(R^d + (a+1)*R))^d)^2

private theorem volume_cost {N R q d a : ℕ} (hR : 0 < R)
    (hq : q ≤ 2 * (4 * ((R^d + (a+1)*R)*N))) :
    ((q:ℝ)^d)^2 ≤ (slopeVolume d a R : ℝ) * (N:ℝ)^d * ((R*N:ℕ):ℝ)^d := by
  have hq' : q ≤ (8*(R^d + (a+1)*R))*N := by
    rw [show (8*(R^d + (a+1)*R))*N = 2 * (4 * ((R^d + (a+1)*R)*N)) by ring]
    exact hq
  norm_cast
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq' d) 2).trans ?_
  rw [mul_pow,mul_pow _ _ 2,sq (N^d),← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by simpa using Nat.mul_le_mul_right N (show 1 ≤ R from hR)) d)

set_option maxHeartbeats 800000 in
theorem integer_replace (e : Coordinates K) (t : Finset ι) (ht : 2 ≤ t.card)
    (j : ι) (hj : j ∈ t) (c : ι → ℤ) (h0 : c j = 0) (hi : Function.Injective c)
    {R N a : ℕ} (hR : 0 < R) (hN : 0 < N) (hc : ∀ i, (c i).natAbs ≤ R)
    (A : Finset (𝓞 K)) (hA : ∀ y ∈ A, ∀ i, (e y i).natAbs ≤ a*N)
    (P M : 𝓞 K → ℝ) {C δ : ℝ} (hC : 0 < C) (hM : ∀ x ∈ A, |M x| ≤ C)
    (hδ : 0 < δ) (hsmall : boxUniformity A t.card (fun y => P y - M y) ≤ δ)
    (w : ι → 𝓞 K → ℂ) (hw : ∀ i ∈ t, ∀ x, ‖w i x‖ ≤ 1) :
    ‖∑ y ∈ A, (P y:ℂ) * ∑ x ∈ cube e (R*N), ∏ i ∈ t, w i (x + c i • y)‖ ≤
      (2 * δ + ((δ⁻¹)^(2^t.card-1) * C ^ (2^t.card : ℕ)) *
        complexBoxUniformity (cube e (R*N)) t.card (w j) ^ (2^t.card : ℕ)) *
          (slopeVolume dK a R : ℝ) * (N:ℝ)^dK * ((R*N:ℕ):ℝ)^dK := by
  let H := (R^dK + (a+1)*R)*N
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨q,hq,hql,hqu⟩ := Nat.exists_prime_lt_and_le_two_mul (4*H) (by positivity)
  let _ : Fintype (ModRing K q) := @Fintype.ofFinite _ (modRing_finite K hq.pos)
  let b (k : ι) := (c k : 𝓞 K)
  have hb : b j = 0 := by simp [b,h0]
  have hu (k : ι) (hk : k ∈ t.erase j) :
      IsUnit (reduceMod K q (b j) - reduceMod K q (b k)) := by
    have hne : c k ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (hi (h.trans h0.symm))
    have hs : R^dK ≤ H := (Nat.le_add_right (R^dK) ((a+1)*R)).trans
      (by simpa using Nat.mul_le_mul_left (R^dK + (a+1)*R) (show 1 ≤ N from hN))
    rw [hb,map_zero,zero_sub]
    exact (int_unit hq (c k) hne ((Nat.pow_le_pow_left (hc k) dK).trans_lt
      (show R^dK < q by omega))).neg
  have h₁ : R*(a*N) + R*N ≤ H := by
    unfold H
    rw [add_mul]
    exact le_add_of_nonneg_of_le (Nat.zero_le _) (by ring_nf; exact le_rfl)
  have h₂ : a*N ≤ R*(a*N) := by
    simpa using Nat.mul_le_mul_right (a*N) (show 1 ≤ R from hR)
  have h₃ : 0 < R*N := by positivity
  have HA := wide_box e A hql.le (fun y hy l => by
    have := hA y hy l
    omega)
  let B := cube e (R*N)
  have hB (x) (hx : x ∈ B) (i) : (e x i).natAbs < R*N := by
    have := (mem_cube_coords e _ x).mp hx i
    omega
  have HB := wide_box e B hql.le (fun x hx l => by
    have := hB x hx l
    omega)
  let D (k : ι) := (B ×ˢ A).image fun p => p.1 + b k * p.2
  have hD (k) (_hk : k ∈ t.erase j) :
      PreservesDiff (D k) (reduceMod K q).toAddMonoidHom := by
    apply wide_box e _ hql.le
    intro z hz i
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hl := hB x hx i
    have hr := Nat.mul_le_mul (hc k) (hA y hy i)
    change (e (x + (c k : 𝓞 K) * y) i).natAbs < H
    rw [← zsmul_eq_mul,map_add,map_zsmul,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id]
    have he := Int.natAbs_add_le (e x i) (c k * e y i)
    rw [Int.natAbs_mul] at he
    omega
  obtain ⟨W,hW,hWj,hsum⟩ := lattice_lift t j hj b hb A B HA HB D hD
    (fun _ _ y hy x hx => Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩) w hw
  have h := complex_replace HA HB t ht j hj _ hu W hW P M hC hM hδ hsmall (w j) hWj
  rw [hsum,norm_div,norm_pow,Complex.norm_natCast,card_modRing,Nat.cast_pow,
    div_le_iff₀ (by have := hq.pos; positivity)] at h
  simp only [b,← zsmul_eq_mul] at h
  refine h.trans ?_
  conv_rhs => rw [mul_assoc,mul_assoc,← mul_assoc _ ((N:ℝ)^dK)]
  refine mul_le_mul_of_nonneg_left (volume_cost hR hqu) ?_
  have ht' : 0 < t.card := by omega
  rw [show (2:ℕ)^t.card = 2^(t.card - 1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel ht'],pow_mul C,pow_mul (complexBoxUniformity _ _ _)]
  positivity

end SarnakK.PrimeTransfer.MarkWave
