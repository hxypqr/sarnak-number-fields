module

public import SarnakK.DetectKReconstruct

/-! # Propagation of small fractional parts to the origin -/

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

theorem Sharp.constant (h : Sharp e d L B ε f) (hl : 0 < L) (he : 0 ≤ ε)
    (hf : Frequent e L M ε f) :
    Tight L 0 (B+B*B) ε (f 0) := by
  obtain ⟨q,hq,hq',R,_,hz,hr,hs⟩ := h
  let _ : Nonempty (Fin L) := ⟨⟨0,hl⟩⟩
  unfold Frequent Dense at hf
  obtain ⟨z,hz'⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hf))
  let x := e.symm (gridPoint z)
  have hx : Near (f x) ε := (Finset.mem_filter.mp hz').2
  have hx' := grid_norm e z
  have hg : |f x-R x-f 0| ≤ B*ε := by
    have h' := hs x 0 (hx'.trans (by linarith)) (by rw [map_zero,norm_zero]; positivity)
    rw [Pi.sub_apply,Pi.sub_apply,hz,sub_zero,map_zero,sub_zero] at h'
    refine (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < L)).mp ?_
    rw [mul_comm _ (B*ε)]
    exact h'.trans (mul_le_mul_of_nonneg_left hx' (by positivity))
  obtain ⟨n,hn⟩ := hx.nat q
  obtain ⟨a,_,ha,_⟩ := hr (m := 1) (x := x) rfl
  refine ⟨q,hq,hq'.trans (Nat.le_add_right _ _),n-a,?_⟩
  rw [Int.cast_sub,← ha,show q*f 0-((n:ℝ)-q*R x) = (q*f x-n)-q*(f x-R x-f 0) by ring]
  refine (abs_sub _ _).trans ((add_le_add hn (show |(q:ℝ)*(f x-R x-f 0)| ≤ q*(B*ε) by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; gcongr)).trans ?_)
  rw [pow_zero,div_one,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
  gcongr

theorem frequent_constant (e : Coordinates K) (d : ℕ) :
    ∃ E : ℕ, ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ ε : ℝ, 0 < ε → (M:ℝ)^E*ε ≤ 1 →
      ∀ f : 𝓞 K → ℝ, (Terms.monomials e d).Spans f → Frequent e L M ε f →
      Tight L 0 (M^E) ε (f 0) := by
  obtain ⟨I,hI⟩ := frequent_coefficients e d (samples e d)
  obtain ⟨J,hJ⟩ := reconstruct e d
  have hc := Cost.param.pow I
  have hb := Cost.param.add hc
  have hs := hb.pow J
  obtain ⟨E,hE⟩ := hc.add (hs.add (hs.mul hs))
  refine ⟨E,?_⟩
  intro M L hM hL ε he hh f hf hg
  specialize hE M hM
  dsimp only at hE
  have hi : M^I ≤ M^E := by omega
  have hu : (M:ℝ)^I*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (M:ℝ)^I ≤ (M:ℝ)^E) he.le).trans hh
  have h₁ : System e d L (M+M^I) ε f := fun x hx j hj hj' =>
    (hI M L hM (hi.trans hL) ε he hu f hf hg x hx j hj hj').mono (by omega) he.le
  have hl := lt_of_lt_of_le (by positivity) hL
  exact ((hJ _ L (by omega) hl ε he.le f hf h₁).constant hl he.le hg).mono (by omega) he.le

end SarnakK.PrimeTransfer.MarkWave.Weyl
