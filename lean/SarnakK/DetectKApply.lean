module

public import SarnakK.DetectKEstimate

/-!
# Passing from the abstract frame to the original parameter ring
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Interpolation Central OrdinaryLaw
open scoped Classical BigOperators commutatorElement Manifold ContDiff


variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M P L : ℕ}

theorem CentralData.frame_quotient (A : X.CentralData s M) (hg : X.ExactGrid)
    (u v : X.G ⧸ X.lattice) :
    (A.frame hg).quotient u v = A.secondQuotient hg u v :=
  (A.quotient_travel hg u v).symm

theorem MalcevSignal.correlation {A : X.CentralData s M} {hg : X.ExactGrid}
    {g : 𝓞 K → X.G} {F : X.G ⧸ X.lattice → ℂ} {m : ℤ}
    (h : MalcevSignal A hg L P g F m) :
    (A.frame hg).Correlation P L (g ∘ e.symm) F m := by
  refine ⟨parameter_pull A g h.polynomial,by rw [Function.comp_apply,map_zero,h.initial],
    h.nonzero,?_,?_,?_,?_⟩
  · intro t u
    change _ ≤ _ * (A.frame hg).quotient ((A.frame hg).line A.j t) ((A.frame hg).line A.j u)
    rw [A.frame_axis,A.frame_axis]
    erw [A.frame_quotient]
    exact h.frequency _ _
  · intro t x
    change F ((A.frame hg).line A.j t*x) = _
    rw [A.frame_axis]
    exact h.character _ _
  · obtain ⟨a,b,ha,hb,hc,hd,he⟩ := h.lip
    refine ⟨a,b,ha,hb,hc,hd,?_⟩
    intro x y
    erw [A.frame_quotient]
    exact he _ _
  rw [cube_average]
  exact h.mean

theorem CentralData.frame_factors (A : X.CentralData s M) (hg : X.ExactGrid)
    {g : 𝓞 K → X.G} (hpoly : A.GroupPolynomial g) (hzero : g 0 = 1)
    (h : (A.frame hg).Factored P L (g ∘ e.symm)) : adaptedFactors A hg L P g := by
  obtain ⟨H,hz,hp,ε,γ,hε,hγ,h₁,h₂,hs,⟨q,hq,hq',hr⟩,hf⟩ := h
  let f (t : 𝓞 K) := (ε (e t))⁻¹ * g t * (γ (e t))⁻¹
  have he := parameter_comp A ε hε
  have ha := parameter_comp A γ hγ
  have hb : f ∈ X.paths :=
    X.paths.mul_mem (X.paths.mul_mem (X.paths.inv_mem ((A.group_polynomial_iff _).mp he))
      ((A.group_polynomial_iff _).mp hpoly)) (X.paths.inv_mem ((A.group_polynomial_iff _).mp ha))
  refine ⟨H,hz,hp,ε ∘ e,f,γ ∘ e,he,A.polynomial hb,ha,?_,?_,?_,?_,⟨q,hq,hq',?_⟩,?_,?_⟩
  · rw [Function.comp_apply,map_zero,h₁]
  · simp [f,h₁,h₂,hzero]
  · rw [Function.comp_apply,map_zero,h₂]
  · intro t ht j
    rw [Function.comp_apply,Function.comp_apply,map_add,timeBasis,e.apply_symm_apply,
      Gauge.delta_eq_travel]
    exact hs (e t) ht j
  · exact fun t ht i => hr (e t) ht i
  · intro t
    simpa only [f,Function.comp_apply,e.symm_apply_apply] using hf (e t)
  intro t
  simp only [f,Function.comp_apply,← mul_assoc,mul_inv_cancel,inv_mul_cancel_right,one_mul]

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
