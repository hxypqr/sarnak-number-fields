module

public import SarnakK.RowSignLinear

/-!
# Integral coordinates on the doubled domain for singleton counts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {I E : Type} [AddCommGroup E]

def pairCoordinates (f : E ≃+ (I → ℤ)) : E × E ≃+ (I ⊕ I → ℤ) where
  toFun x := Sum.elim (f x.1) (f x.2)
  invFun x := (f.symm (x ∘ Sum.inl), f.symm (x ∘ Sum.inr))
  left_inv x := by simp [Function.comp_def]
  right_inv x := by
    funext i
    rcases i with i|i <;> simp
  map_add' x y := by
    funext i
    rcases i with i|i <;> simp

def pairBody (Ω : Set (I → ℝ)) : Set (I ⊕ I → ℝ) :=
  {x | x ∘ Sum.inl ∈ Ω ∧ x ∘ Sum.inr ∈ Ω}

theorem pairBody_convex {Ω : Set (I → ℝ)} (h : Convex ℝ Ω) :
    Convex ℝ (pairBody Ω) :=
  fun _ hx _ hy _ _ ha hb hab =>
    ⟨h hx.1 hy.1 ha hb hab,h hx.2 hy.2 ha hb hab⟩

theorem pairBody_box {Ω : Set (I → ℝ)} {N : ℝ} (h : ∀ x ∈ Ω, ∀ i, |x i| ≤ N) :
    ∀ x ∈ pairBody Ω, ∀ i, |x i| ≤ N := by
  rintro x hx (i|i)
  · exact h _ hx.1 i
  exact h _ hx.2 i

theorem pairBody_integral (f : E ≃+ (I → ℤ)) {Ω : Set (I → ℝ)} {D : Finset E}
    (h : ∀ x, x ∈ D ↔ (fun i => (f x i:ℝ)) ∈ Ω) :
    ∀ x, x ∈ D ×ˢ D ↔ (fun i => (pairCoordinates f x i:ℝ)) ∈ pairBody Ω := by
  intro x
  rw [Finset.mem_product,h,h]
  rfl

variable [Fintype I]

theorem pairBody_volume {Ω : Set (I → ℝ)} (h : MeasurableSet Ω) :
    MeasurableSet (pairBody Ω) ∧ volume.real (pairBody Ω) = volume.real Ω ^ 2 := by
  let f := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => ℝ)
  have hp : MeasurePreserving f volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ I => ℝ)
  change MeasurableSet (f ⁻¹' (Ω ×ˢ Ω)) ∧ volume.real (f ⁻¹' (Ω ×ˢ Ω)) = _
  refine ⟨(h.prod h).preimage f.measurable,?_⟩
  rw [measureReal_def,hp.measure_preimage (h.prod h).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,sq,measureReal_def]

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def cubeCoordinates (e : Coordinates K) (m : ℕ) :
    CubeSpace (𝓞 K) m ≃+ (Axis dK m → ℤ) where
  toEquiv := flatten e m
  map_add' x y := by
    funext i
    rcases i with ⟨i,_|j⟩ <;> simp [flatten]

theorem cubeGeometry (e : Coordinates K) {m : ℕ} (w : ℕ) (b : CubeSpace (𝓞 K) m)
    {R : ℝ} (hr : 0 < ⌊R⌋₊) (hb : ‖realParameters e b‖ ≤ (⌊R⌋₊:ℝ)) :
    Convex ℝ (classBody e w b R) ∧ MeasurableSet (classBody e w b R) ∧
    (∀ x ∈ classBody e w b R, ∀ i, |x i| ≤ (classScale R:ℝ)) ∧
    ∀ z, z ∈ latticeDomain K (centredBox e R) w b ↔
      (fun i => (cubeCoordinates e m z i:ℝ)) ∈ classBody e w b R := by
  refine ⟨affineBody_convex _ _ _, (affineBody_closed _ _ _).measurableSet,?_,
    fun z => (mem_classBody e w b z R hr).symm⟩
  intro x hx i
  have hq : 1 ≤ (classModulus w:ℝ) := by
    exact_mod_cast (show 1 ≤ classModulus w from classModulus_pos _)
  rw [classScale,Nat.cast_mul,Nat.cast_ofNat]
  exact affineBody_coord hq (Nat.cast_pos.mpr hr)
    (fun i => by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hb) hx i

end SarnakK.PrimeClasses
