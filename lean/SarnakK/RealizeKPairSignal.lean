module

public import SarnakK.RealizeKPairTest

/-!
# A significant product mean gives a normalized central signal

Both initial points are reduced separately. The mean is exactly
unchanged, since the unbounded right factors are lattice elements.
The central line is taken in the first copy of the group.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw Vertical AddCircle
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D B L : ℕ} {j : Fin p.dim}
    {F H : Space p.dim → ℂ} {m : ℤ}

def center {G : Type} [Group G] (g : 𝓞 K → G) (a z : G) (n : 𝓞 K) :=
  a⁻¹*g n*z⁻¹

theorem center_mem {X : PolynomialSpace e} {g : 𝓞 K → X.G} (hg : g ∈ X.paths)
    (a z : X.G) : center g a z ∈ X.paths :=
  X.paths.mul_mem (X.paths.mul_mem (X.constant a⁻¹) hg) (X.constant z⁻¹)

omit [NumberField K] in
theorem center_initial {G : Type} [Group G] {g : 𝓞 K → G} {a z : G}
    (h : g 0 = a*z) : center g a z 0 = 1 := by
  rw [center,h,inv_mul_cancel_left,mul_inv_cancel]

theorem decompose (h : NilSize M s D) (x : M.G) :
    ∃ a z : M.G, ‖M.law.coord a‖ ≤ 1 ∧ z ∈ M.lattice ∧ x = a*z := by
  obtain ⟨a,ha,ha'⟩ := h.exactAction.representative x
  exact ⟨a,a⁻¹*x,ha',QuotientGroup.eq.mp ha,(mul_inv_cancel_left _ _).symm⟩

def BoundedOrigin (M : Realization p) (x a z : M.G × M.G) : Prop :=
  ‖M.law.coord a.1‖ ≤ 1 ∧ ‖M.law.coord a.2‖ ≤ 1 ∧
    z ∈ M.lattice.prod M.lattice ∧ x = a*z

theorem pair_decompose (h : NilSize M s D) (x : M.G × M.G) :
    ∃ a z, BoundedOrigin M x a z := by
  obtain ⟨a,y,ha,hy,h₁⟩ := decompose h x.1
  obtain ⟨b,w,hb,hw,h₂⟩ := decompose h x.2
  exact ⟨(a,b),(y,w),ha,hb,⟨hy,hw⟩,Prod.ext h₁ h₂⟩

def raw (M : Realization p) (F H : Space p.dim → ℂ) (x : M.G × M.G) :=
  F (M.law.coord x.1) * conj (H (M.law.coord x.2))

theorem mean_center (e : Coordinates K) (L : ℕ)
    (hF : p.chart.Observable p.L F) (hH : p.chart.Observable p.L H)
    (g : 𝓞 K → M.G × M.G) (a z : M.G × M.G) (hz : z ∈ M.lattice.prod M.lattice) :
    cubeMean e L (test M F H a) (center g a z) = cubeMean e L (raw M F H) g := by
  unfold cubeMean
  refine Finset.expect_congr rfl fun n _ => ?_
  rw [center,test_lattice hF hH a _ _ ((M.lattice.prod M.lattice).inv_mem hz)]
  simp only [test,read,raw,Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,
    mul_inv_cancel_left]

theorem signal (h : NilSize M s D) (hd : 2 ≤ D)
    (hs : s+1 ≤ D) (hr : (s+1)^(p.dim+p.dim) ≤ D)
    (hb : D ≤ B) (hc : D^pairPower s ≤ B)
    (hF : p.chart.Observable p.L F) (hH : p.chart.Observable p.L H)
    (hj : ∀ i, i ≤ j) (hf : Character M j m F) (hm : m ≠ 0) (hm' : m.natAbs ≤ D)
    {g : 𝓞 K → M.G × M.G} (hg : g ∈ (square e M s).paths)
    (hmean : (B:ℝ)⁻¹ ≤ ‖cubeMean e L (raw M F H) g‖) :
    ∃ a z, BoundedOrigin M (g 0) a z ∧
      PolynomialSpace.CentralSignal (((data e h j hj).pair).enlarge hb)
        L (center g a z) (test M F H a) m := by
  obtain ⟨a,z,ha,hb',hz,he⟩ := pair_decompose h (g 0)
  refine ⟨a,z,⟨ha,hb',hz,he⟩,center_mem (X := square e M s) hg a z,center_initial he,
    hm,?_,test_unit hF hH a,test_lattice hF hH a,?_,?_,?_⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hm'.trans hb
  · exact fun t x => test_character h hj hf a x t
  · intro x y
    exact (test_lip e h hd hs hr hF hH ha hb' x y).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (norm_nonneg _))
  rw [mean_center e L hF hH g a z hz]
  exact hmean

end SarnakK.PrimeTransfer.MarkWave.NilPair
