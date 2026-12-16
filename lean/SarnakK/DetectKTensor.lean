module

public import SarnakK.DetectKHigherCoefficients
public import SarnakK.CharBridgeRecDifference
public import SarnakK.CharBridgeRecTensor
public import SarnakK.HeckeBridgeMultilinear

/-! # Reconstructing a homogeneous component in the lattice basis -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}


def points (e : Coordinates K) (j : ℕ) : Finset (𝓞 K) :=
  Finset.univ.image fun p : (Fin j → Fin dK) × Finset (Fin j) =>
    ∑ i ∈ p.2, axes e (p.1 i)

theorem points_contains (e : Coordinates K) (v : Fin j → Fin dK) :
    Contains (points e j) (axes e ∘ v) := by
  refine ⟨0,fun s => ?_⟩
  rw [zero_add]
  exact Finset.mem_image.mpr ⟨(v,s),Finset.mem_univ _,rfl⟩

def Rational (q : ℕ) (R : 𝓞 K → ℝ) :=
  ∀ {m : ℕ} {x y : 𝓞 K}, reduceMod K m x = reduceMod K m y → Cong m q (R x) (R y)

theorem rational_diag (e : Coordinates K) {a : (Fin j → Fin dK) → ℝ}
    (ha : ∀ v, Denom q (a v)) : Rational q (diag e a) := by
  intro m x y he
  apply Cong.sum
  intro v _
  obtain ⟨n,hn⟩ := ha v
  have h : Cong m 1 (mono e v x) (mono e v y) := by
    simp only [mono,Int.cast_prod]
    simpa using Cong.prod (u := fun _ => 1) Finset.univ (fun i _ => lattice_congr e he (v i))
  simpa only [mul_one] using (Cong.same hn).mul h

theorem extract (hf : Form e j f) {W : ℝ} (hq : 0 < q) (hL : 0 < L)
    (hit : ∀ t ∈ points e j, Near (q * f t) (W/(L:ℝ)^j)) :
    ∃ a b : (Fin j → Fin dK) → ℝ, f = diag e a ∧
      (∀ v, Denom (q*j.factorial) (b v)) ∧
      ∀ v, (L:ℝ)^j * |a v - b v| ≤ 2^j*W := by
  obtain ⟨M,hM⟩ := hf.multilinear
  let a := fun v : Fin j → Fin dK => polarize M (axes e ∘ v) / (j.factorial:ℝ)
  have he : f = diag e a := by
    funext t
    rw [hM,diag]
    unfold a
    have ht := diag_tensor e (polarize M) t
    rw [polarize_diag,diag] at ht
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact ht)
  have ha (x) (hx : x ∈ points e j) : Near ((q:ℝ)*M (fun _ => x)) (W/(L:ℝ)^j) := by
    rw [← hM]
    exact hit x hx
  let D := q*j.factorial
  have hD : 0 < D := by unfold D; positivity
  have hg (v) : Near ((D:ℝ)*a v) (2^j*W/(L:ℝ)^j) := by
    have hv := polar_near M (points e j) ha _ (points_contains e v)
    rw [smul_apply,nsmul_eq_mul,← mul_div_assoc] at hv
    convert hv using 1
    unfold D a
    rw [Nat.cast_mul]
    field_simp
  unfold Near at hg
  choose n hn using hg
  refine ⟨a,fun v => (n v:ℝ)/D,he,fun v => ⟨n v,by change (D:ℝ)*_ = _; field_simp⟩,?_⟩
  intro v
  specialize hn v
  rw [show (D:ℝ)*a v-n v = D*(a v-(n v:ℝ)/D) by field_simp,abs_mul,Nat.abs_cast,
    le_div_iff₀ (by positivity)] at hn
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hD : (1:ℝ) ≤ D)) (by positivity)) hn

end SarnakK.PrimeTransfer.MarkWave.Weyl
