module

public import SarnakK.DetectKStageDrop

/-! # Unscaling an affine progression in a polynomial phase -/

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


open Polynomial

def site (a : 𝓞 K) (q : ℕ) (t : 𝓞 K) := a+q • t

def Progression (e : Coordinates K) (L M : ℕ) (f : 𝓞 K → ℝ) :=
  ∃ a : 𝓞 K, ‖rawTime e a‖ ≤ L ∧ ∃ q N : ℕ, 0 < q ∧ q ≤ M ∧ 0 < N ∧
    L ≤ M*N ∧ Large e N M (f ∘ site a q)

variable {M N : ℕ} {a : 𝓞 K}

theorem Progression.mono (h : Progression e L M f) (hm : 0 < M) (hb : M ≤ B) :
    Progression e L B f := by
  obtain ⟨a,ha,q,N,hq,hq',hn,hl,hh⟩ := h
  exact ⟨a,ha,q,N,hq,hq'.trans hb,hn,hl.trans (Nat.mul_le_mul_right _ hb),
    (inv_anti₀ (by positivity) (Nat.cast_le.mpr hb)).trans hh⟩

theorem site_span (hf : (Terms.monomials e d).Spans f) (a : 𝓞 K) (q : ℕ) :
    (Terms.monomials e d).Spans (f ∘ site a q) := by
  let p : 𝓞 K →+ 𝓞 K :=
    { toFun := fun t => q • t
      map_zero' := smul_zero _
      map_add' := fun x y => smul_add _ _ _ }
  exact hf.affine p a

def shiftedPart (d j q : ℕ) (a : 𝓞 K) (f : 𝓞 K → ℝ) (t : 𝓞 K) :=
  part d j (f ∘ site a q) (t-a)/(q:ℝ)^j

theorem shifted_recover (hf : (Terms.monomials e d).Spans f) (a : 𝓞 K) (hq : 0 < q) :
    (∑ j ∈ Finset.range (d+1), shiftedPart d j q a f) = f := by
  funext t
  obtain ⟨P,hp,he⟩ := hf.rays a (t-a)
  have h₁ (n : ℕ) : (f ∘ site a q) (n • (t-a)) = P.eval ((n:ℝ)*q) := by
    rw [Function.comp_apply,site,← mul_smul,he,Nat.cast_mul,mul_comm]
  have h₂ (j : ℕ) : shiftedPart d j q a f t = P.coeff j := by
    rw [shiftedPart,part_eval,show (fun n : ℕ => (f ∘ site a q) (n • (t-a))) =
      (fun n : ℕ => P.eval ((n:ℝ)*q)) from funext h₁,blend_scale hp,mul_div_cancel_right₀ _ (by positivity)]
  have h := he 1
  rw [one_smul,add_sub_cancel,Nat.cast_one,eval_range hp] at h
  simpa only [Finset.sum_apply,h₂,one_pow,mul_one] using h.symm

theorem shifted_constant (hf : (Terms.monomials e d).Spans f) (a : 𝓞 K) (q : ℕ)
    (x y : 𝓞 K) : shiftedPart d 0 q a f x = shiftedPart d 0 q a f y := by
  rw [shiftedPart,shiftedPart,(part_form (site_span hf a q) 0).constant (x-a),
    (part_form (site_span hf a q) 0).constant (y-a)]

end SarnakK.PrimeTransfer.MarkWave.Weyl
