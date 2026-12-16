module

public import SarnakK.PrefixBridgeObservation

/-!
# Prefix weights seen on ideal quotients

A prefix weight may use only part of the common modulus. Coprimality
is needed only for this part. All the assertions under multiplication
hold pointwise, including at states outside the empirical support.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

theorem readIdeal_dilateState (e : Coordinates K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (a : 𝓞 K) (x : CompactOrbit K) :
    readIdeal e I hI (dilateState e a x) = Ideal.Quotient.mk I a * readIdeal e I hI x := by
  unfold readIdeal
  rw [← map_mul]
  refine ideal_eq_of_residue e I hI _ _ fun j => ?_
  exact residueLift_mod e _ _ j

omit [NumberField K] in
theorem prefix_unit {I : Ideal (𝓞 K)} {a : 𝓞 K}
    (hc : IsCoprime I (Ideal.span {a})) : IsUnit (Ideal.Quotient.mk I a) := by
  obtain ⟨x,hx,y,hy,h⟩ := Ideal.isCoprime_iff_exists.mp hc
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hy
  have he := congrArg (Ideal.Quotient.mk I) h
  rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_add,map_one] at he
  exact isUnit_iff_exists_inv.mpr ⟨_,he⟩

omit [NumberField K] in
theorem prefix_zero_iff {I : Ideal (𝓞 K)} {a : 𝓞 K}
    (hc : IsCoprime I (Ideal.span {a})) (z : 𝓞 K ⧸ I) :
    Ideal.Quotient.mk I a * z = 0 ↔ z = 0 := by
  simpa only [mul_zero] using (prefix_unit hc).mul_right_inj (b := z) (c := 0)

variable {e : Coordinates K} {ι : Type} {D : PrefixBundle e ι}

structure PrefixResidues (D : PrefixBundle e ι) where
  q : ι → Ideal (𝓞 K)
  ne : ∀ i, q i ≠ ⊥
  f : ∀ i, (𝓞 K ⧸ q i) → ℝ
  invariant : ∀ i, ∀ u : 𝓞 K ⧸ q i, IsUnit u → ∀ z : 𝓞 K ⧸ q i, f i (u*z) = f i z
  repr : ∀ i y, D.w i y = f i (readIdeal e (q i) (ne i) y.2)

variable (W : PrefixResidues D)

theorem PrefixResidues.dilate (i : ι) (p : 𝓞 K)
    (hc : IsCoprime (W.q i) (Ideal.span {p})) (y : Y) :
    D.w i (timedDilate e p y) = D.w i y := by
  rw [W.repr,W.repr]
  change W.f i (readIdeal e (W.q i) (W.ne i) (dilateState e p y.2)) = _
  rw [readIdeal_dilateState,W.invariant i _ (prefix_unit hc)]

variable [Fintype ι] {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (hq : ∀ i, J ≤ W.q i)

def PrefixResidues.read (z : 𝓞 K ⧸ J) (i : ι) : ℝ :=
  W.f i (Ideal.Quotient.factor (hq i) z)

theorem PrefixResidues.read_ae (h : TimedSamples e Ω R l μ) :
    ∀ᵐ y ∂μ, ∀ i, W.read hq (readIdeal e J hJ y.2) i = D.w i y := by
  have ha (i : ι) := h.readIdeal_factor hJ (W.ne i) (hq i)
  filter_upwards [ae_all_iff.mpr ha] with y hy i
  rw [read,hy i,W.repr]

theorem PrefixResidues.read_shift (h : TimedSamples e Ω R l μ) :
    ∀ᵐ y ∂μ, ∀ x : 𝓞 K, ∀ i, W.read hq (readIdeal e J hJ y.2 + Ideal.Quotient.mk J x) i =
      D.w i (timedShift e x y) := by
  have ha (i : ι) := h.readIdeal_factor hJ (W.ne i) (hq i)
  filter_upwards [ae_all_iff.mpr ha] with y hy x i
  rw [W.repr]
  change W.read hq _ i = W.f i (readIdeal e (W.q i) (W.ne i) (shiftState e x y.2))
  rw [readIdeal_shiftState,read,map_add,Ideal.Quotient.factor_mk,hy i]

include hJ in
theorem PrefixResidues.defect_eq [Fintype (𝓞 K ⧸ J)] (h : TimedSamples e Ω R l μ)
    (hs : ∀ x, MeasurePreserving (timedShift e x) μ μ) :
    (∫ y, D.defect y ∂μ) = μ.real Set.univ *
      (𝔼 z : 𝓞 K ⧸ J, ((∑ i, W.read hq z i) - 1)^2) := by
  refine Eq.trans ?_ (timed_residue_integral e μ hs J hJ
    (fun z => ((∑ i, W.read hq z i) - 1)^2))
  refine integral_congr_ae ?_
  filter_upwards [W.read_ae hJ hq h] with y hy
  simp only [PrefixBundle.defect,hy]

end SarnakK.OrdinaryLaw
