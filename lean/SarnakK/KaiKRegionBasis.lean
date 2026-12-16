module

public import SarnakK.MixedKKaiBasis
public import SarnakK.KaiKEntropyBasis

/-!
# Independence of the basis in the two number-field conclusions

The real domain undergoes exactly the same linear coordinate change as
the integral vectors. All the finite windows are therefore identical,
before taking any limit.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory NumberField
open PrimeClasses.Kai PrimeTransfer OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

theorem betweenBases_inverse (e f : Coordinates K) (x : V) :
    betweenBases f e (betweenBases e f x) = x := by
  have hb (i : J) : betweenBases f e (betweenBases e f (Pi.basisFun ℝ J i)) =
      Pi.basisFun ℝ J i := by
    have he : rawTime e (timeBasis e i) = Pi.basisFun ℝ J i := by
      funext j
      change (e (timeBasis e i) j : ℝ) = _
      rw [timeBasis,e.apply_symm_apply,Pi.basisFun_apply]
      by_cases h : j = i <;> simp [h]
    rw [← he,betweenBases_raw,betweenBases_raw]
  rw [← (Pi.basisFun ℝ J).sum_repr x]
  simp only [map_sum,map_smul,hb]

def realCoordinateChange (e f : Coordinates K) : V ≃L[ℝ] V :=
  { (betweenBases e f).toLinearMap with
    invFun := betweenBases f e
    left_inv := betweenBases_inverse e f
    right_inv := betweenBases_inverse f e
    continuous_toFun := (betweenBases e f).continuous
    continuous_invFun := (betweenBases f e).continuous }

theorem region_change_basis (e f : Coordinates K) (Ω : Set V)
    (hΩ : Bornology.IsBounded Ω) (hbd : volume (frontier Ω) = 0) :
    ∃ Ψ : Set V, Bornology.IsBounded Ψ ∧ volume (frontier Ψ) = 0 ∧
      region e Ψ = region f Ω := by
  let T := realCoordinateChange f e
  let Ψ := T '' Ω
  have hb : Bornology.IsBounded Ψ := T.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ
  refine ⟨Ψ,hb,?_,?_⟩
  · change volume (frontier (T.toHomeomorph '' Ω)) = 0
    rw [← T.toHomeomorph.image_frontier]
    change volume (T '' frontier Ω) = 0
    rw [Measure.addHaar_image_continuousLinearEquiv,hbd,mul_zero]
  funext R
  by_cases hR : 0 < R
  · ext n
    rw [mem_region e Ψ hb hR,mem_region f Ω hΩ hR]
    have he : (fun j => (e n j : ℝ)/R) = T (fun j => (f n j : ℝ)/R) := by
      have hx : T (R⁻¹ • rawTime f n) = R⁻¹ • rawTime e n := by
        rw [map_smul]
        exact congrArg (R⁻¹ • ·) (betweenBases_raw f e n)
      have vector (g : Coordinates K) : (fun j => (g n j:ℝ)/R) = R⁻¹ • rawTime g n := by
        funext j
        rw [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
        rfl
      rw [vector e,vector f,hx]
    rw [he]
    exact T.injective.mem_set_image
  simp [region,hR]

theorem OrdinaryChowla.changeBasis {e : Coordinates K} (h : OrdinaryChowla e)
    (f : Coordinates K) : OrdinaryChowla f := by
  intro Ω hΩ hbd
  obtain ⟨Ψ,hΨ,hbd',he⟩ := region_change_basis e f Ω hΩ hbd
  rw [← he]
  exact h Ψ hΨ hbd'

theorem UniformSarnak.changeBasis {e : Coordinates K} (h : UniformSarnak e)
    (f : Coordinates K) : UniformSarnak f := by
  intro Ω hΩ hbd w X _ _ T hT ht F hF
  obtain ⟨Ψ,hΨ,hbd',he⟩ := region_change_basis e f Ω hΩ hbd
  rw [← he]
  exact h Ψ hΨ hbd' w X T hT (ht.changeBasis hT e) F hF

theorem theorem12_one_basis (e : Coordinates K) :
    Theorem12 K ↔ (Hecke.Hypothesis K → OrdinaryChowla e) :=
  ⟨fun h hK => h hK e,fun h hK f => (h hK).changeBasis f⟩

theorem theorem11_one_basis (e : Coordinates K) :
    Theorem11 K ↔ (Hecke.Hypothesis K → UniformSarnak e) :=
  ⟨fun h hK => h hK e,fun h hK f => (h hK).changeBasis f⟩

end SarnakK
