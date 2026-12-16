module

public import SarnakK.CharBridgeRecSample
public import SarnakK.CharBridgeRecDifference
public import SarnakK.HeckeBridgeMultilinear

/-! # Returning from the top differences to a rational homogeneous form -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {R h s j T Q q W : ℕ}

def denominator (j Q q : ℕ) : ℕ := Q.factorial^j * q * j.factorial

def budget (e : Coordinates K) (s j Q q W : ℕ) : ℕ :=
  dK^j * ((cost Q)^j * (2^j * (q*W)) * sampleHeight e s ^ j)

theorem de_scale {x ε : ℝ} {D : ℕ} (hD : 0 < D) (hR : 0 < R)
    (hh : 0 < h) (he : Near ((D:ℝ)*x) (ε/(h:ℝ)^j/(R:ℝ)^j)) :
    ∃ y, Denom D y ∧ ((R:ℝ)*h)^j * |x-y| ≤ ε := by
  obtain ⟨n,hn⟩ := he
  have h₀ : 0 < (D:ℝ) := by positivity
  refine ⟨n/D,⟨n,by field_simp⟩,?_⟩
  rw [mul_pow, mul_comm]
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),
    show (D:ℝ)*x-n = D*(x-(n:ℝ)/D) by field_simp,abs_mul,abs_of_pos h₀] at hn
  refine le_trans ?_ hn
  rw [mul_assoc ((D:ℝ) * _)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hD)) (by positivity)

theorem from_denom {x y : ℝ} (hh : 0 < h) (hy : Denom q y)
    (hxy : (h:ℝ)^j * |x-y| ≤ W) :
    Near ((q:ℝ)*x) (((q:ℝ)*W)/(h:ℝ)^j) := by
  obtain ⟨n,hn⟩ := hy
  refine ⟨n,(le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [← hn,← mul_sub,abs_mul,Nat.abs_cast,mul_assoc,mul_comm |x-y|]
  exact mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)

set_option maxHeartbeats 900000 in
theorem recover (hQ : 0 < Q) (hR : cost Q ≤ R) (hq : 0 < q) (hh : 0 < h)
    (hsmall : 6 * Q.factorial * 2^j * q * W < h^j)
    (hT : 2^dK * 2^j * T ≤ Q)
    {E : Finset (𝓞 K)} (hE : Many (centredBox e R) j T (Contains E))
    {f : 𝓞 K → ℝ} (hf : Form e j f)
    (hit : ∀ x ∈ E, ∃ y, Denom q y ∧ (h:ℝ)^j * |f x-y| ≤ W) :
    ∃ g, Form e j g ∧ (∀ x, Denom (denominator j Q q) (g x)) ∧
      ∀ x, Samples e s x → ((R:ℝ)*h)^j * |f x-g x| ≤ budget e s j Q q W := by
  obtain ⟨M,hM⟩ := hf.multilinear
  have hr := hQ.trans_le (cost_ge.trans hR)
  let ε := (q:ℝ)*W/(h:ℝ)^j
  have ha (x) (hx : x ∈ E) : Near ((q:ℝ) * M (fun _ => x)) ε := by
    obtain ⟨y,hy,ht⟩ := hit x hx
    rw [← hM]
    exact from_denom hh hy ht
  have h₁ : 6 * (Q.factorial:ℝ) * (2^j * ε) < 1 := by
    unfold ε
    rw [← mul_assoc, ← mul_div_assoc,div_lt_one (by positivity)]
    have h' : 6 * (Q.factorial:ℝ) * 2^j * q * W < (h:ℝ)^j := by exact_mod_cast hsmall
    linarith
  let D := denominator j Q q
  let a := fun v : Fin j → Fin dK => polarize M (axes e ∘ v) / (j.factorial:ℝ)
  have hD : 0 < D := by unfold D denominator; positivity
  have good (v : Fin j → Fin dK) : ∃ y, Denom D y ∧
      ((R:ℝ)*h)^j * |a v-y| ≤ (cost Q:ℝ)^j * (2^j * ((q:ℝ)*W)) := by
    have hp := multilinear_hit hQ hR (by unfold ε; positivity) h₁ hT
      (q • polarize M) (hE.mono (polar_near M E ha))
      (axes e ∘ v) (fun i => axes_unit e (v i))
    apply de_scale hD hr hh
    rw [smul_apply,nsmul_eq_mul] at hp
    have hn : 0 < (j.factorial:ℝ) := by positivity
    convert hp using 1
    · simp only [D,denominator,Nat.cast_mul,Nat.cast_pow,a]
      field_simp
    · unfold ε
      ring
  choose b hb he using good
  refine ⟨diag e b,diag_form _ _,diag_denom _ hb,?_⟩
  intro x hx
  have heq : f x = diag e a x := by
    rw [hM,diag]
    unfold a
    have ht := diag_tensor e (polarize M) x
    rw [polarize_diag,diag] at ht
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact ht)
  rw [heq]
  simpa only [budget,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    diag_error (L := ((R:ℝ)*h)^j) (by positivity) he hx

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport