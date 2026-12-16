module

public import SarnakK.DetectKDensity

/-! # Directional polynomial coefficients on parallel lattice lines -/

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


def jet (d j : ℕ) (f : 𝓞 K → ℝ) (x v : 𝓞 K) :=
  part d j (fun t => f (x+t)) v

theorem jet_span (hf : (Terms.monomials e d).Spans f) (j : ℕ) (v : 𝓞 K) :
    (Terms.monomials e d).Spans (fun x => jet d j f x v) := by
  unfold jet
  simp only [part_eval,blend]
  refine Terms.Spans.sums _ (f := fun i x => f (x+(i+1) • v) * (Interpolation.gridWeight d j i:ℝ)) ?_
  intro i _
  have hh : (Terms.monomials e d).Spans (fun x => f (x+(i+1) • v)) := by
    simpa only [Function.comp_def,site,one_smul,add_comm _ ((i+1) • v)] using
      site_span hf ((i+1) • v) 1
  simpa only [mul_comm _ (Interpolation.gridWeight d j i : ℝ)] using hh.scalar (Interpolation.gridWeight d j i : ℝ)

theorem jet_form (hf : (Terms.monomials e d).Spans f) (j : ℕ) (x : 𝓞 K) :
    Form e j (jet d j f x) := by
  have hh : (Terms.monomials e d).Spans (fun t => f (x+t)) := by
    simpa only [Function.comp_def,site,one_smul] using site_span hf x 1
  exact part_form hh _

def Lines (e : Coordinates K) (d L R N M : ℕ) (f : 𝓞 K → ℝ) :=
  Dense M fun z : Fin dK → Fin L =>
    Dense M fun w : Fin dK → Fin R =>
      ∀ j, 0 < j → j ≤ d →
        Near (jet d j f (e.symm (gridPoint z)) (e.symm (gridPoint w))) (M/(N:ℝ)^j)

theorem Lines.pick (h : Lines e d L R N M f)
    (hl : 0 < L) (hj : 0 < j) (hj' : j ≤ d)
    (hv : ∀ x, Frequent e R M (M/(N:ℝ)^j) (jet d j f x) →
      Tight R j W (M/(N:ℝ)^j) (jet d j f x v)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ W ∧ Frequent e L (M*W) (M*W/(N*R:ℝ)^j)
      (mult q (fun x => jet d j f x v)) := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hl⟩⟩
  let g (q : ℕ) (z : Fin dK → Fin L) := Near (q*jet d j f (e.symm (gridPoint z)) v) (M*W/(N*R:ℝ)^j)
  have hp : Dense M (fun z => ∃ q ∈ Finset.Icc 1 W, g q z) := by
    refine Dense.mono h (fun z hz => ?_) le_rfl
    obtain ⟨q,hq,hq',hh⟩ := hv (e.symm (gridPoint z))
      (Dense.mono hz (fun _ hw => hw j hj hj') le_rfl)
    refine ⟨q,Finset.mem_Icc.mpr ⟨hq,hq'⟩,?_⟩
    unfold g
    rw [mul_pow,← div_div,mul_comm (M:ℝ),mul_div_assoc]
    exact hh
  obtain ⟨q,hq,hg⟩ := Dense.pick _ g hp
  rw [show (Finset.Icc 1 W).card = W by simp] at hg
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hq
  exact ⟨q,h₁,h₂,hg⟩

end SarnakK.PrimeTransfer.MarkWave.Weyl
