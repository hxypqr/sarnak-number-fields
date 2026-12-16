module

public import SarnakK.RealizeKPairExtension

/-!
# A common two-step comparison for a fixed graph code

Both vertices are now polynomial maps for the same integral skew law.
The left error is polynomially small on the full enlarged comparison
ball. The right correction has one denominator depending only on the
graph code, the common rational modulus and the fixed dimensions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift OrdinaryLaw Lifting MvPolynomial MarkGraph GraphLie
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D Q r a b d l : ℕ}
    {h : NilSize M s D} {φ : M.G ≃* M.G}
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

def comparisonPower (n r s a b : ℕ) :=
  productPower (projectedPower n s (1+(a+graphPower r b)) b a) a

theorem FixedGraph.compare (S : SkewQuotient h r (D^a)) (hd : CompareReady K p.dim s D)
    (hb : 0 < b) (hl : D^b ≤ l)
    {c : GraphCode (Fin p.dim) (D^graphPower p.dim b)} (hi : Implements h φ (decode c))
    {g k : Fin p.dim → MvPolynomial J ℝ} (hg : ∀ i, (g i).totalDegree ≤ s)
    (hk : ∀ i, (k i).totalDegree ≤ s) {x y m : 𝓞 K}
    (hf : FixedGraph e h b l (dilated e M g k
      (cubeOrigin e x m d) (cubeOrigin e y m d) (x*d) (y*d)) φ Q) :
    CubeComparison e S.law (vertex M S.π g) (vertex M (S.π ∘ φ) k)
      x y m d l D (s*(s*s)) (compareDen dK p.dim s (codeDen c) Q)
      ((D:ℝ)^comparisonPower dK p.dim s a b) := by
  obtain ⟨ε,f,γ,hε,_,hγ,h₀,_,_,hstep,hr,_,_,he⟩ := hf
  have hD := hd.basic.ready.two
  obtain ⟨T,U⟩ := S.linear.pair hi (le_trans (by decide) hD) hd.basic.ready.dim
  obtain ⟨E,hE,hE'⟩ := T.extend (ε := fun t => (ε t).1) hε.1
  obtain ⟨F,hF,hF'⟩ := U.extend (ε := fun t => (ε t).2) hε.2
  obtain ⟨R,hR,hR'⟩ := T.extend (ε := fun t => (γ t).1) hγ.1
  obtain ⟨P,hP,hP'⟩ := U.extend (ε := fun t => (γ t).2) hγ.2
  have hL : S.law.scale ≤ (D:ℝ)^a := by simpa only [Nat.cast_pow] using S.scale
  refine ⟨fun t => TwoStep.mul S.law.B (E t) (TwoStep.inverse (F t)),
    fun t => TwoStep.mul S.law.B (TwoStep.inverse (P t)) (R t),?_,?_,?_⟩
  · refine compare_ext e S.law (pair_param e x m d (T.vertex e hg))
      (pair_param e y m d (U.vertex e hk)) (pair_mul S.law hE (pair_inv hF))
      (pair_mul S.law (pair_inv hP) hR) ?_
    intro t
    have ht := congrArg S.π (he t)
    simp only [dilated,orbit,φ.map_inv,S.map_mul,S.map_inv] at ht
    simp only [vertex,param_raw,hE',hF',hR',hP',Function.comp_apply]
    exact ht
  · have h₁ : CharSteps e M l (D^b) (fun t => (ε t).1) :=
      fun t ht i hi => ((space e M s).pair_first (ε (t+timeBasis e i)*(ε t)⁻¹)).trans (hstep t ht i hi)
    have h₂ : CharSteps e M l (D^b) (fun t => (ε t).2) :=
      fun t ht i hi => ((space e M s).pair_second (ε (t+timeBasis e i)*(ε t)⁻¹)).trans (hstep t ht i hi)
    exact small_product S.law hD hL
      (T.growth hd hb hl h₁ (((space e M s).pair_first (ε 0)).trans h₀) hL hE hE')
      (U.growth hd hb hl h₂ (((space e M s).pair_second (ε 0)).trans h₀) hL hF hF')
  have h₁ : RationalPath M.law.coord Q (fun t => (γ t).1) := fun he i => hr he (Sum.inl i)
  have h₂ : RationalPath M.law.coord Q (fun t => (γ t).2) := fun he i => hr he (Sum.inr i)
  exact integral_ratio S.law (U.integral h₂ hP hP') (T.integral h₁ hR hR')

end SarnakK.PrimeTransfer.MarkWave.NilPair
