module

public import SarnakK.MixedKKaiIdeal
public import SarnakK.RaisingBridgeMetric
public import SarnakK.RaisingBridgeBoxRoom

/-!
# A small nonzero element of each integral ideal

Apply pigeonholing to an integral cube of side just larger than the
d-th root of the index. The resulting element generates a subideal of
bounded index, with archimedean sizes bounded above uniformly.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "dK" => Module.finrank ℚ K

def idealRadius (I : IdlK) := (I.absNorm:ℝ)^((dK:ℝ)⁻¹)

variable {I : Ideal (𝓞 K)}

theorem idealRadius_pos (hi : I ≠ 0) : 0 < idealRadius I :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (norm_pos hi)) _

theorem idealRadius_pow (I : IdlK) : idealRadius I ^ dK = I.absNorm :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) Module.finrank_pos.ne'

theorem small_ideal (e : Coordinates K) (hi : I ≠ 0) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ a ∈ I ∧ a ∈ centredBox e (idealRadius I) := by
  let m := ⌊idealRadius I⌋₊+1
  let _ : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp (norm_pos hi).ne'
  let _ : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have hc : (Finset.univ : Finset (𝓞 K ⧸ I)).card < (cube e m).card := by
    rw [Finset.card_univ,ideal_quotient_card,card_cube]
    have hm : idealRadius I < (m:ℝ) := by
      unfold m
      rw [Nat.cast_succ]
      exact Nat.lt_floor_add_one _
    have hd : 0 < dK := Module.finrank_pos
    have ht := pow_lt_pow_left₀ hm (idealRadius_pos hi).le hd.ne'
    rw [idealRadius_pow] at ht
    exact_mod_cast ht
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=Ideal.Quotient.mk I) (fun _ _ => Finset.mem_univ _)
  refine ⟨x-y,sub_ne_zero.mpr hne,Ideal.Quotient.eq.mp hxy,?_⟩
  rw [mem_centredBox]
  intro j
  rw [map_sub,Pi.sub_apply]
  have hu := (mem_cube_coords _ _ _).mp hx j
  have hv := (mem_cube_coords _ _ _).mp hy j
  unfold m at hu hv
  omega

theorem small_cofactor (e : Coordinates K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : IdlK, I ≠ 0 →
      ∃ (T : IdlK) (a : 𝓞 K), a ≠ 0 ∧ I*T = Ideal.span {a} ∧ 0 < T.absNorm ∧
        (T.absNorm:ℝ) ≤ C ∧ ∀ φ : K →+* ℂ, ‖φ (a:K)‖ ≤ C * idealRadius I := by
  obtain ⟨c,_,hc⟩ := coordinate_norm_cap e
  obtain ⟨M,_,hm⟩ := centred_embedding_cap e
  refine ⟨max 1 (max c M),le_max_left _ _,fun I hi => ?_⟩
  obtain ⟨a,ha,ha',hb⟩ := small_ideal e hi
  obtain ⟨T,ht⟩ := Ideal.dvd_span_singleton.mpr ha'
  have hr := idealRadius_pos hi
  have hi' : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr (norm_pos hi)
  have hn : (Ideal.span {a} : IdlK) ≠ 0 := by
    rw [Ne,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
    exact ha
  refine ⟨T,a,ha,ht.symm,norm_pos (right_ne_zero_of_mul (ht ▸ hn : I*T ≠ 0)),?_,?_⟩
  · have hf := hc _ hr.le a (by
      intro j
      have h := (mem_centredBox _ _ _).mp hb j
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le hr.le))
    rw [ht,map_mul,Nat.cast_mul,idealRadius_pow,mul_comm c] at hf
    exact (le_of_mul_le_mul_left hf hi').trans ((le_max_left _ _).trans (le_max_right _ _))
  intro φ
  exact (hm _ hr.le a hb φ).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) hr.le)

end SarnakK.PrimeClasses.Kai.Vaughan
