module

public import SarnakK.RaisingBridgeCommonFamily
public import SarnakK.HeckeBridgeCuts

/-!
# Partitioning a lattice window into short translated cubes

Each fibre costs exactly two additional linear inequalities per
coordinate. Its diameter is at most the original radius divided by
the refinement parameter, even when that quotient is less than one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open OrdinaryLaw MarkWave
variable {e : Coordinates K} {z : 𝓞 K} {I : Set (𝓞 K)}
    {q k : ℕ} {R : ℝ}

theorem CutRegion.cube (hI : CutRegion k I) (e : Coordinates K) (a : 𝓞 K) (N : ℕ) :
    CutRegion (k+2*dK) {n | n ∈ I ∧ a+n ∈ SarnakK.cube e N} := by
  obtain ⟨u,hu⟩ := hI
  obtain ⟨v,hv⟩ := cube_cuts e N
  let r i := pullCut 1 a (v i)
  refine ⟨Fin.append u r,?_⟩
  intro n
  rw [Fin.forall_fin_add]
  simp only [Set.mem_ofPred_eq,Fin.append_left,Fin.append_right,r,pullCut_iff,one_mul,hv,hu]

abbrev SubboxIndex (K : Type) [Field K] [NumberField K] (q : ℕ) :=
  Fin (Module.finrank ℚ K) → Fin (2*q)

private theorem offset_key {m N : ℕ} (hN : 0 < N) (hm : m < q*N)
    (t : ℤ) (ht : |t| ≤ (m:ℤ)) (j : Fin (2*q)) :
    ((t+m).toNat/N) % (2*q) = j.val ↔
      0 ≤ t + m - (j.val:ℤ)*N ∧ t + m - (j.val:ℤ)*N < N := by
  rw [abs_le] at ht
  let v := (t+m).toNat
  have hv : (v:ℤ) = t+m := Int.toNat_of_nonneg (by omega)
  have hv' : v < 2*q*N := by
    rw [mul_assoc]
    omega
  have hlt : v/N < 2*q := (Nat.div_lt_iff_lt_mul hN).mpr hv'
  change v/N % (2*q) = j.val ↔ _
  rw [Nat.mod_eq_of_lt hlt,← hv]
  constructor
  · intro h
    have ha := Nat.div_mul_le_self v N
    have hb := (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_self (v/N))
    rw [h] at ha hb
    rw [Nat.succ_mul] at hb
    constructor
    · exact sub_nonneg.mpr (by exact_mod_cast ha)
    exact sub_lt_iff_lt_add'.mpr (by exact_mod_cast hb)
  rintro ⟨ha,hb⟩
  have hlo : j.val*N ≤ v := by exact_mod_cast sub_nonneg.mp ha
  have hhi : v < (j.val+1)*N := by
    rw [Nat.succ_mul]
    exact_mod_cast sub_lt_iff_lt_add'.mp hb
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hN).mpr hhi))
    ((Nat.le_div_iff_mul_le hN).mpr hlo)

theorem subwindow (e : Coordinates K) (hI : CutRegion k I)
    (hs : ∀ n ∈ I, n-z ∈ centredBox e R) (hR : 0 < R) (hq : 0 < q) :
    ∃ key : 𝓞 K → SubboxIndex K q, ∀ a,
      CutRegion (k+2*dK) {n | n ∈ I ∧ key n = a} ∧
      ∀ x ∈ I, key x = a → ∀ y ∈ I, key y = a →
        ‖rawTime e x - rawTime e y‖ ≤ R/q := by
  let m := ⌊R⌋₊
  let N := ⌊R/q⌋₊+1
  have hN : 0 < N := Nat.succ_pos _
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hm : m < q*N := by
    have hl : R/q < (N:ℝ) := by simpa only [N,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (R/q)
    have hh := (Nat.floor_le hR.le).trans_lt ((div_lt_iff₀ hq').mp hl)
    rw [mul_comm] at hh
    exact_mod_cast hh
  let key (n : 𝓞 K) (i : Fin dK) : Fin (2*q) :=
    ⟨((e (n-z) i + m).toNat/N) % (2*q),Nat.mod_lt _ (by positivity)⟩
  let u (a : SubboxIndex K q) :=
    e.symm (fun i => (m:ℤ) - e z i - (a i).val*N)
  refine ⟨key,?_⟩
  intro a
  have he (n) (hn : n ∈ I) : key n = a ↔ u a + n ∈ cube e N := by
    rw [funext_iff,mem_cube_coords]
    apply forall_congr'
    intro i
    have ht : |e (n-z) i| ≤ (m:ℤ) := by
      have hb := (mem_centredBox e R _).mp (hs n hn) i
      rw [abs_le]
      omega
    rw [Fin.ext_iff]
    refine (offset_key hN hm _ ht (a i)).trans ?_
    rw [map_add,Pi.add_apply,show e (u a) = _ from e.apply_symm_apply _]
    simp only [map_sub,Pi.sub_apply]
    constructor <;> intro h <;> omega
  constructor
  · have hx : {n | n ∈ I ∧ key n = a} = {n | n ∈ I ∧ u a+n ∈ cube e N} := by
      ext n
      exact and_congr_right (he n)
    rw [hx]
    exact hI.cube _ _ _
  intro x hx hxa y hy hya
  rw [← map_sub]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hh := short_cube_bound e ((he x hx).mp hxa) ((he y hy).mp hya)
    (by positivity : 0 ≤ R/q) j
  rw [add_sub_add_left_eq_sub] at hh
  exact hh

end SarnakK.PrimeTransfer
