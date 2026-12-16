module

public import SarnakK.DetectKFrequent

/-! # Scalar factorization retaining the return radius -/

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

omit [NumberField K] in
theorem tight_joint (S : Finset (𝓞 K)) (hε : 0 ≤ ε) (h : ∀ t ∈ S, Tight L j B ε (f t)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B^S.card ∧
      ∀ t ∈ S, Near (q*f t) ((B:ℝ)^(S.card+1)*ε/(L:ℝ)^j) := by
  unfold Tight at h
  choose! m hm hm' hh using h
  let q := ∏ i ∈ S, m i
  have hq : 0 < q := Finset.prod_pos hm
  have hq' : q ≤ B^S.card := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod hm'
  refine ⟨q,hq,hq',?_⟩
  intro i hi
  obtain ⟨a,ha⟩ := (show m i ∣ q from Finset.dvd_prod_of_mem m hi)
  have ha' := (Nat.le_mul_of_pos_left a (hm i hi)).trans (ha ▸ hq' : m i * a ≤ B^S.card)
  rw [ha,Nat.mul_comm,Nat.cast_mul,mul_assoc]
  apply ((hh i hi).nat a).mono
  rw [← mul_div_assoc,← mul_assoc,pow_succ]
  gcongr
  exact_mod_cast ha'

def Sharp (e : Coordinates K) (d L B : ℕ) (ε : ℝ) (f : 𝓞 K → ℝ) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∃ R : 𝓞 K → ℝ,
    (Terms.monomials e d).Spans R ∧ R 0 = 0 ∧ Rational q R ∧ Regular e L (B*ε) (f-R)

theorem Sharp.mono (h : Sharp e d L B ε f) (hBD : B ≤ D) (he : 0 ≤ ε) :
    Sharp e d L D ε f := by
  obtain ⟨q,hq,hq',R,hR,hz,hr,hs⟩ := h
  exact ⟨q,hq,hq'.trans hBD,R,hR,hz,hr,hs.mono (by gcongr)⟩

theorem Sharp.add (hf : Sharp e d L B ε f) (hg : Sharp e d L D ε g) (he : 0 ≤ ε) :
    Sharp e d L (B*D+(B+D)) ε (f+g) := by
  obtain ⟨q,hq,hq',R,hR,hz,hr,hs⟩ := hf
  obtain ⟨p,hp,hp',S,hS,hz',hr',hs'⟩ := hg
  refine ⟨q*p,by positivity,(Nat.mul_le_mul hq' hp').trans (Nat.le_add_right _ _),R+S,
    hR.plus hS,by rw [Pi.add_apply,hz,hz',zero_add],hr.add hr',?_⟩
  rw [add_sub_add_comm]
  exact (hs.add hs').mono (by rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul]; exact le_add_of_nonneg_left (by positivity))

theorem sharp_form (hj : 0 < j) (hjd : j ≤ d) (hf : Form e j f) (he : 0 ≤ ε)
    (hL : 0 < L) (hit : ∀ t ∈ points e j, Tight L j B ε (f t)) :
    Sharp e d L (splitCost e j B) ε f := by
  obtain ⟨q,hq,hq',hh⟩ := tight_joint (points e j) he hit
  obtain ⟨a,b,rfl,hb,he'⟩ := extract hf hq hL hh
  refine ⟨q*j.factorial,by positivity,(Nat.mul_le_mul_right _ hq').trans (Nat.le_add_right _ _),
    diag e b,(diag_form e b).1.raise hjd,?_,rational_diag e hb,(diag_lip hL he').mono ?_⟩
  · simpa [zero_pow hj.ne'] using (diag_form e b).2 0 0
  unfold splitCost
  push_cast
  rw [add_mul]
  simp only [mul_assoc]
  exact le_add_of_nonneg_left (by positivity)

end SarnakK.PrimeTransfer.MarkWave.Weyl
