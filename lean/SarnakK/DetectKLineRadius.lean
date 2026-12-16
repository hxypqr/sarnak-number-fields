module

public import SarnakK.DetectKLineCoefficient

/-! # Recovering one global coefficient from the two recurrence scales -/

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

open AddCircle Vertical
open scoped ComplexConjugate

variable {M H W : ℕ} {ε : ℝ}

variable {D : ℕ} {g : 𝓞 K → ℝ}


variable {N R : ℕ} {x v : 𝓞 K}


omit [NumberField K] in
theorem line_radius (hM : 0 < M) (hjd : j ≤ d)
    (hn : 0 < N) (hr : 0 < R) (hl : 0 < L) (hL : L ≤ M*(N*R))
    (hq : 0 < q) (hq' : q ≤ W)
    (h : Tight L 0 D (M*W/(N*R:ℝ)^j) (mult q (fun x => jet d j f x v) 0)) :
    Tight L j (D*(M*W)*M^d) 1 (part d j f v) := by
  obtain ⟨p,hp,hp',ht⟩ := h
  have hz : jet d j f 0 v = part d j f v := by simp [jet]
  rw [mult,hz,← mul_assoc,pow_zero,div_one,← Nat.cast_mul] at ht
  refine ⟨p*q,by positivity,?_,ht.mono ?_⟩
  · exact (Nat.mul_le_mul hp' (hq'.trans (Nat.le_mul_of_pos_left W hM))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hM _))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : (L:ℝ)^j ≤ M^d*(N*R:ℝ)^j := by
    have h' : (L:ℝ) ≤ M*(N*R:ℝ) := by exact_mod_cast hL
    refine (pow_le_pow_left₀ (by positivity) h' j).trans ?_
    rw [mul_pow]
    gcongr
    exact_mod_cast hM
  push_cast
  rw [mul_one,mul_assoc _ ((M:ℝ)^d)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem line_recover (e : Coordinates K) (d : ℕ) :
    ∃ E : ℕ, ∀ M L R N : ℕ, 2 ≤ M → M^E ≤ L → M^E ≤ R → M^E ≤ N → L ≤ M*(N*R) →
    ∀ f : 𝓞 K → ℝ, (Terms.monomials e d).Spans f → Lines e d L R N M f →
      System e d L (M^E) 1 f := by
  obtain ⟨I,hI⟩ := frequent_coefficients e d (samples e d)
  obtain ⟨J,hJ⟩ := frequent_constant e d
  have hb := Cost.param.mul (Cost.param.pow I)
  have hc := hb.pow J
  obtain ⟨E,hE⟩ := hb.add (hc.add ((hc.mul hb).add ((hc.mul hb).mul (Cost.param.pow d))))
  refine ⟨E,?_⟩
  intro M L R N hM hL hR hN hlen f hf hh v hv j hj hj'
  let W := M^I
  let B := M*W
  let D := B^J
  have he : B + (D + (D*B+D*B*M^d)) ≤ M^E := hE M hM
  have hw : W ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have hb : 2 ≤ B := hM.trans (Nat.le_mul_of_pos_right _ (by unfold W; positivity))
  have hl := lt_of_lt_of_le (by positivity) hL
  have hr := lt_of_lt_of_le (by positivity) hR
  have hn := lt_of_lt_of_le (by positivity) hN
  have hu : (M:ℝ)^I*(M/(N:ℝ)^j) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity),mul_comm]
    exact_mod_cast (show B ≤ N by omega).trans (Nat.le_self_pow hj.ne' _)
  have h₁ (x : 𝓞 K) (hx : Frequent e R M (M/(N:ℝ)^j) (jet d j f x)) :
      Tight R j W (M/(N:ℝ)^j) (jet d j f x v) := by
    have ha := jet_form hf j x
    have h := hI M R hM (show W ≤ R by omega) _ (by positivity) hu _
      (ha.1.raise hj') hx v hv j hj hj'
    simpa only [ha.part hj' j,ite_true] using h
  obtain ⟨q,hq,hq',hg⟩ := hh.pick hl hj hj' h₁
  have hu' : (B:ℝ)^J*(M*W/(N*R:ℝ)^j) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    exact_mod_cast (show D*B ≤ N by omega).trans ((Nat.le_mul_of_pos_right N hr).trans
      (Nat.le_self_pow hj.ne' _))
  have hf' := span_multiple (jet_span hf j v) q
  have h₂ := hJ B L hb (show D ≤ L by omega) _ (by unfold W; positivity) hu' _ hf' hg
  exact (line_radius (by omega) hj' hn hr hl hlen hq hq' h₂).mono (show D*B*M^d ≤ M^E by omega) zero_le_one

end SarnakK.PrimeTransfer.MarkWave.Weyl
