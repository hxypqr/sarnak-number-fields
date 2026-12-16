module

public import SarnakK.KaiKStripCell

/-!
# Uniform control of shifted lattice sums

For each exit point, moving backwards along the shift gives many
points in a slightly larger box. Each of these points is obtained in
at most the prescribed number of exits along a line.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "R" => 𝓞 K

variable {I T : Ideal (𝓞 K)} {a : 𝓞 K} {L : ℝ}

local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {H : ℝ} {t x : 𝓞 K} {l b : ℕ}

theorem back_in_box (hH : 1 ≤ H) (hl : 0 < l)
    (hx : x ∈ centredBox e (H+1)) (ht : t ∈ cube e l)
    {i : ℕ} (hi : i ≤ ⌊H/l⌋₊) : x - i • t ∈ centredBox e (2*H+1) := by
  refine (mem_centredBox ..).mpr fun j => ?_
  have h₁ := (mem_centredBox ..).mp hx j
  obtain ⟨h₂,h₃⟩ := (mem_cube_coords ..).mp ht j
  rw [map_sub,Pi.sub_apply,map_nsmul,Pi.smul_apply]
  refine (Int.natAbs_sub_le ..).trans ?_
  rw [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast,Nat.le_floor_iff (by linarith)]
  have h₄ : (i:ℝ)*l ≤ H := (le_div_iff₀ (by positivity)).mp
    ((Nat.le_floor_iff (by positivity)).mp hi)
  have h₅ := (Nat.le_floor_iff (by linarith : 0 ≤ H+1)).mp h₁
  have h₆ : ((e t j).natAbs:ℝ) ≤ l := by exact_mod_cast (show (e t j).natAbs ≤ l by omega)
  push_cast
  linarith [mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg i : (0:ℝ) ≤ i)]

theorem cover_count (hH : 1 ≤ H) (hl : 0 < l) (ht : t ∈ cube e l)
    {A : Finset R} (ha : A ⊆ centredBox e (H+1))
    (hd : ∀ y : R, Departures (fun i : ℕ => y + i • t ∈ A) b) :
    (A.image (· + t) \ A).card * (⌊H/l⌋₊+1) ≤
      (centredBox e (2*H+1)).card * b := by
  unfold Departures at hd
  choose S hs hk using hd
  let Z := centredBox e (2*H+1)
  let D := A.image (· + t) \ A
  let n := ⌊H/l⌋₊ + 1
  have hh : (D ×ˢ Finset.range n).card ≤ (Z.sigma S).card := by
    refine Finset.card_le_card_of_injOn (fun z => ⟨z.1 - t - z.2 • t,z.2⟩) ?_ ?_
    · rintro ⟨z,i⟩ h
      obtain ⟨hz,hi⟩ := Finset.mem_product.mp h
      obtain ⟨hz,hout⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_sigma.mpr ⟨?_,?_⟩
      · simp only [add_sub_cancel_right]
        exact back_in_box hH hl (ha hx) ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      · apply hk
        · simpa using hx
        · simpa only [add_sub_cancel_right,succ_nsmul,←add_assoc,sub_add_cancel] using hout
    · rintro ⟨z,i⟩ _ ⟨w,k⟩ _ he
      obtain ⟨he,hf⟩ := Sigma.mk.inj_iff.mp he
      have heq : i = k := hf.eq
      subst k
      exact Prod.ext (sub_left_inj.mp (sub_left_inj.mp he)) rfl
  rw [Finset.card_product,Finset.card_range,Finset.card_sigma] at hh
  exact hh.trans ((Finset.sum_le_sum fun y _ => hs y).trans (by simp [Z]))

theorem cover_count_real (hH : 1 ≤ H) (hl : 0 < l) (ht : t ∈ cube e l)
    {A : Finset R} (ha : A ⊆ centredBox e (H+1))
    (hd : ∀ y : R, Departures (fun i : ℕ => y + i • t ∈ A) b) :
    ((A.image (· + t) \ A).card:ℝ)*H ≤ (7*H)^dK * b * l := by
  have hc := cover_count hH hl ht ha hd
  have hZ : ((centredBox e (2*H+1)).card:ℝ) ≤ (7*H)^dK := by
    rw [OrdinaryLaw.centredBox_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.floor_le (by linarith : 0 ≤ 2*H+1)]) _
  set D := A.image (· + t) \ A
  have hd' : (D.card:ℝ) * ((⌊H/l⌋₊:ℝ)+1) ≤ ((centredBox e (2*H+1)).card:ℝ) * b :=
    by exact_mod_cast hc
  calc
    _ ≤ (D.card:ℝ) * (((⌊H/l⌋₊:ℝ)+1)*l) :=
      mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity)).mp
        (Nat.lt_floor_add_one (H/l))).le (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hd'.trans (mul_le_mul_of_nonneg_right hZ (by positivity))) (by positivity)

end SarnakK.PrimeClasses.Kai.Vaughan
