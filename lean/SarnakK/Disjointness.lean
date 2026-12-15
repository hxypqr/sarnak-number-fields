module

public import SarnakK.Arithmetic
public import SarnakK.Dynamics
public import SarnakK.Complex

/-!
# From even correlations to uniform disjointness

The theorem for an arbitrary bounded real weight on an additive group
is independent of the arithmetic and the geometry of the sampling windows.
-/

@[expose] public section

namespace SarnakK
open Filter Topology
open scoped NumberField Classical

variable {G X : Type} [AddCommGroup G] [MetricSpace X] [CompactSpace X]
  {A : ℝ → Finset G} {W : ℝ → ℝ} {a : G → ℝ}
  {Q : ℕ → Finset G} {T : G → X → X}

theorem disjoint_of_even (reg : RegularWindows A W)
    (ha : ∀ n, |a n| ≤ 1) (hc : EvenCorrelations A W a)
    (hQ : Tendsto (fun H => (Q H).card) atTop atTop)
    (hT : IsContinuousAction T) (ht : ZeroEntropy Q T)
    (f : X → ℂ) (hf : Continuous f) :
    Tendsto (fun R => ⨆ x : X, ‖(∑ n ∈ A R, (a n : ℂ) * f (T n x)) / (W R : ℂ)‖)
      atTop (𝓝 0) :=
  tendsto_iSup_of_uniform
    (u := fun R x => (∑ n ∈ A R, (a n : ℂ) * f (T n x)) / (W R : ℂ))
    (uniform_complex reg.pos (bounded_real reg ha hc hQ hT ht) f hf)

variable {D : ℕ}

/-- The discrete half-open cube in a fixed system of integral coordinates. -/
noncomputable def cube (e : G ≃+ (Fin D → ℤ)) (H : ℕ) : Finset G :=
  (Finset.univ : Finset (Fin D → Fin H)).map
    ⟨fun v => e.symm (fun i => (v i : ℕ)),
     by
      intro v w hvw
      have h := e.symm.injective hvw
      funext i
      apply Fin.ext
      exact Int.ofNat_inj.mp (congrFun h i)⟩

@[simp] theorem card_cube (e : G ≃+ (Fin D → ℤ)) (H : ℕ) :
    (cube e H).card = H ^ D := by
  simp [cube, Fintype.card_fun]

theorem card_cube_tendsto (e : G ≃+ (Fin D → ℤ)) (hd : 0 < D) :
    Tendsto (fun H => (cube e H).card) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨max b 1, fun H hH => ?_⟩
  rw [card_cube]
  have h1 := (le_max_right b 1).trans hH
  exact ((le_max_left b 1).trans hH).trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ h1 (show 1 ≤ D from hd)))

variable {K : Type} [Field K] [NumberField K]

/-- The same specialization works for each of the two principal-ideal weights. -/
theorem disjoint_of_affine {F : ℝ → Finset (𝓞 K)} (reg : RegularWindows F W)
    (hc : AffineChowla F W) (w : Weight)
    (e : 𝓞 K ≃+ (Fin D → ℤ)) (hd : 0 < D)
    {S : 𝓞 K → X → X} (hS : IsContinuousAction S) (ht : ZeroEntropy (cube e) S)
    (f : X → ℂ) (hf : Continuous f) :
    Tendsto (fun R => ⨆ x : X, ‖(∑ n ∈ F R, (weight w n : ℂ) * f (S n x)) / (W R : ℂ)‖)
      atTop (𝓝 0) :=
  disjoint_of_even reg (abs_weight_le_one w) (hc.even_correlations w)
    (card_cube_tendsto e hd) hS ht f hf

end SarnakK
