module

public import SarnakK.RaisingBridgeTupleUniform
public import SarnakK.HeckeBridgeCover

/-!
# Sampling prime-power profiles at aligned starts

The weights here are counting weights. A complete period need
only fit along an index side. No modulus from a large prime is
used in this step.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}

open RecordFit

@[instance_reducible] def gridClasses (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (J : ℕ)
    (p : ↥P) : Fintype (𝓞 K ⧸ (principalRow P p)^J) := by
  have hn : principalRow P p ≠ 0 := (hp _ p.property).ne_zero
  have h : Ideal.absNorm ((principalRow P p)^J) ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp (pow_ne_zero _ hn)
  exact @Fintype.ofFinite _ ((Ideal.absNorm_ne_zero_iff _).mp h)

theorem profile_fibre (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    {h : 𝓞 K} (hh : ∀ p, h ∉ principalRow P p) {x y : 𝓞 K}
    (he : profile P J (h*x) = profile P J (h*y)) :
    x-y ∈ period P J := by
  apply Ideal.mem_iInf.mpr
  intro p
  have hcop : IsCoprime (Ideal.span {h}) (principalRow P p) := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra hne
    have hz := hp _ p.property
    have eq := ((Ideal.isPrime_of_prime hz).isMaximal_of_ne_bot hz.ne_zero).eq_of_le hne
      (show principalRow P p ≤ Ideal.span {h} ⊔ principalRow P p from le_sup_right)
    exact hh p ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans eq.ge))
  have hpow : IsCoprime (Ideal.span {h}) ((principalRow P p)^J) := hcop.pow_right
  obtain ⟨a,ha,b,hb,ht⟩ := Ideal.isCoprime_iff_exists.mp hpow
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
  have hxy : h*x - h*y ∈ (principalRow P p)^J := Ideal.Quotient.eq.mp (congrFun he p)
  rw [← mul_sub] at hxy
  have hu := ((principalRow P p)^J).add_mem (((principalRow P p)^J).mul_mem_left c hxy)
    (((principalRow P p)^J).mul_mem_right (x-y) hb)
  rw [← mul_assoc,mul_comm c h,← add_mul,ht,one_mul] at hu
  exact hu

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L Y C δ η : ℝ} {k h : ℕ}
    [∀ p : ↥P, Fintype (𝓞 K ⧸ (principalRow P p)^J)]

theorem profile_card (hi : Coprime P) :
    Fintype.card (Profile P J) = Ideal.absNorm (period P J) := by
  let _ := Fintype.ofEquiv (Profile P J) (profileEquiv hi J).symm
  exact (Fintype.card_congr (profileEquiv hi J)).symm.trans (ideal_quotient_card _)

theorem aligned_profiles (G : AnnulusGrid e L Y h C δ)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hi : Coprime P)
    (hh : ∀ p, (h:𝓞 K) ∉ principalRow P p)
    (hper : (Ideal.absNorm (period P J) : ℝ) ≤ Y) :
    BlockSample (fun _ : GridSet K L Y => 1) (fun y => profile P J (gridStart h y))
      (1 * (2*(C*Y))^dK) := by
  obtain ⟨z,N,hN,hN',hbox⟩ := G.box
  let f (y : GridSet K L Y) := y.val-z
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (sub_left_injective he)
  have hv (y) : f y ∈ cube e N := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (hbox y.property)
    unfold f
    rw [← he,add_sub_cancel_left]
    exact ha
  have hy := G.large
  have hc := G.scale_pos.trans_le G.scale_upper
  refine weighted_fibres _ _ zero_le_one (by positivity) (fun _ => zero_le_one)
    (fun _ => le_rfl) ?_
  intro t
  have hu (x y : GridSet K L Y)
      (he : profile P J (gridStart h x) = profile P J (gridStart h y)) :
      f x-f y ∈ period P J := by
    rw [show f x-f y = x.val-y.val by unfold f; abel]
    exact profile_fibre hp hh he
  obtain ⟨a,ha⟩ := translated_fibre _ _ _ hf hv _ hu t
  rw [profile_card hi]
  have hpos : 0 < Ideal.absNorm (period P J) := by
    rw [← profile_card hi]
    exact Fintype.card_pos
  have hn := Ideal.absNorm_eq_zero_iff.not.mp hpos.ne'
  have hb := (Nat.cast_le (α := ℝ)).mpr (box_residue_count e _ hn a N).2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add] at hb
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (Nat.cast_nonneg _)).trans
    (hb.trans (pow_le_pow_left₀ (by positivity) ?_ _))
  linarith only [hper,hN,hN']

theorem PeriodEnvelope.grid (b : PeriodEnvelope e S k h P J η)
    (G : AnnulusGrid e L Y h C δ) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Coprime P) (hh : ∀ p, (h:𝓞 K) ∉ principalRow P p)
    (hper : (Ideal.absNorm (period P J) : ℝ) ≤ Y) :
    ∃ b : 𝓞 K → ℝ, LocalEnvelope e S k h P J b ∧
      (∑ y : GridSet K L Y, b (gridStart h y)) ≤ η * (2*C)^dK * (h*Y)^dK := by
  obtain ⟨b,hb,havg,hlocal⟩ := b
  refine ⟨_,hlocal,?_⟩
  have hsample := aligned_profiles G hp hi hh hper
  have hv := hsample.bound b hb
  simp only [one_mul] at hv
  have hY := G.large
  have hC := G.scale_pos.trans_le G.scale_upper
  exact hv.trans ((mul_le_mul_of_nonneg_left havg (by positivity)).trans_eq
    (by rw [← mul_assoc (2:ℝ),mul_pow,mul_pow (h:ℝ) Y]; ring))

end Ordered
end SarnakK.PrimeTransfer
