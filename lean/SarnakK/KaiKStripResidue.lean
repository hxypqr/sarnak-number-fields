module

public import SarnakK.MixedKKaiStrip

/-!
# Residues and integral affine parameters for short ideal-factor sums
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

def valid (T : IdlK) (u : R) : Prop :=
  Ideal.span {(T.absNorm:R)} ∣ Ideal.span {u} * T

def stripResidues (e : Coordinates K) (T : IdlK) : Finset R :=
  (cube e T.absNorm).filter (valid T)

theorem stripResidues_card (e : Coordinates K) (T : IdlK) :
    (stripResidues e T).card ≤ T.absNorm ^ dK :=
  (Finset.card_filter_le ..).trans (card_cube ..).le

theorem valid_iff (T : IdlK) (u : R) :
    valid T u ↔ ∀ z ∈ T, (T.absNorm:R) ∣ u*z := by
  rw [valid, Ideal.dvd_iff_le, Ideal.span_singleton_mul_le_iff]
  simp only [Ideal.mem_span_singleton]

theorem valid_add_iff (T : IdlK) (r t : R) :
    valid T (r + (T.absNorm:R)*t) ↔ valid T r := by
  rw [valid_iff,valid_iff]
  simp only [add_mul,mul_assoc,dvd_add_left (dvd_mul_right _ _)]

theorem Balanced.mem (ha : Balanced L I T a) : a ∈ T :=
  Ideal.dvd_span_singleton.mp ⟨I,ha.ideal.symm.trans (mul_comm ..)⟩

theorem quot_distribute {r : R} (t : R) (hm : 0 < T.absNorm) (ha : a ∈ T) (hr : valid T r) :
    quot T.absNorm (a*(r + (T.absNorm:R)*t)) = quot T.absNorm (a*r) + a*t := by
  have hf : (T.absNorm:R) ∣ a*r := by rw [mul_comm]; exact (valid_iff ..).mp hr _ ha
  apply quot_eq hm
  rw [mul_add,mul_add,quot_mul hf]
  ring

theorem modular_decompose (e : Coordinates K) {m : ℕ} (hm : 0 < m) (u : R) :
    ∃ r ∈ cube e m, ∃ t : R, u = r + (m:R)*t := by
  obtain ⟨r,he⟩ := (cube_reduction_bijective e hm).2 (reduceMod K m u)
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he.symm)
  exact ⟨r,r.property,t,sub_eq_iff_eq_add'.mp ht⟩

theorem modular_unique {e : Coordinates K} {m : ℕ} (hm : 0 < m) {r s t v : R}
    (hr : r ∈ cube e m) (hs : s ∈ cube e m) (he : r + (m:R)*t = s + (m:R)*v) :
    r = s ∧ t = v := by
  have hz : reduceMod K m (m:R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hf := congrArg (reduceMod K m) he
  simp only [map_add,map_mul,hz,zero_mul,add_zero] at hf
  have h := congrArg Subtype.val
    ((cube_reduction_bijective e hm).1 (a₁ := ⟨r,hr⟩) (a₂ := ⟨s,hs⟩) hf)
  change r = s at h
  subst s
  exact ⟨rfl,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') (add_left_cancel he)⟩

theorem residue_bound {e : Coordinates K} {m : ℕ} (hm : 0 < m) {r t : R} {H : ℝ}
    (hH : 0 ≤ H) (hr : r ∈ cube e m) (hu : r + (m:R)*t ∈ centredBox e H) :
    t ∈ centredBox e (H+1) := by
  refine (mem_centredBox ..).mpr fun j => ?_
  have he : m * (e t j).natAbs = (e (r + (m:R)*t) j - e r j).natAbs := by
    rw [map_add,Pi.add_apply,add_sub_cancel_left,← nsmul_eq_mul,map_nsmul,Pi.smul_apply,
      nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
  obtain ⟨h₁,h₂⟩ := (mem_cube_coords ..).mp hr j
  have h₃ := (mem_centredBox ..).mp hu j
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [he,Nat.floor_add_one hH,mul_add,mul_one]
  refine (Int.natAbs_sub_le ..).trans (Nat.add_le_add
    (h₃.trans (Nat.le_mul_of_pos_left _ hm)) ?_)
  omega

end SarnakK.PrimeClasses.Kai.Vaughan
