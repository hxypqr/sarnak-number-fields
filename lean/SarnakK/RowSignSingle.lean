module

public import SarnakK.RowSignProduct
public import SarnakK.RowSignDensities

/-!
# Singleton estimates by two independent coordinate projections
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

private theorem ind_prob (R : Type) [CommRing R] [Fintype R] :
    (𝔼 z : R × R, if ∀ j ∈ (Finset.univ : Finset Bool), IsUnit (chooseBlock j z)
      then (1:ℝ) else 0) = ((Nat.card Rˣ:ℝ) / Fintype.card R)^2 := by
  let f (x : R) := if IsUnit x then (1:ℝ) else 0
  let e : Rˣ ≃ {x : R // IsUnit x} := {
    toFun := fun x => ⟨x,x.isUnit⟩
    invFun := fun x => x.property.unit
    left_inv := fun x => Units.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp) }
  have hs : ∑ x : R, f x = (Nat.card Rˣ:ℝ) := by
    simp only [f,Finset.sum_boole,Nat.card_congr e,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    div_pow,sq,sq,← hs,Finset.sum_mul_sum]
  refine congrArg (fun t : ℝ => t / ((Fintype.card R:ℝ) * Fintype.card R)) ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : IsUnit x <;> by_cases hy : IsUnit y <;> simp [chooseBlock,f,hx,hy]

private theorem projection_factors (K : Type) [Field K] [NumberField K] :
    FormDensities Finset.univ (fun _ : Bool => (0:𝓞 K))
      (pairForm (K := K) (LinearMap.id : 𝓞 K →ₗ[𝓞 K] 𝓞 K)) (fun _ => 1) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro p hp
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  let Z := ModRing K p
  let r := reduceMod K p
  have h (a b : 𝓞 K) : r a = r b ↔ ∃ t : 𝓞 K, a = b + (p:𝓞 K)*t := by
    rw [show r = reduceMod K p from rfl,reduceMod,Ideal.Quotient.eq,Ideal.mem_span_singleton]
    exact exists_congr fun _ => sub_eq_iff_eq_add'
  refine ⟨Z × Z,inferInstance,Prod.map r r,?_,?_,chooseBlock,?_,?_⟩
  · rintro ⟨x,y⟩
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(a,b),Prod.ext ha hb⟩
  · intro x y
    constructor
    · intro he
      obtain ⟨u,hu⟩ := (h _ _).mp (congrArg Prod.fst he)
      obtain ⟨v,hv⟩ := (h _ _).mp (congrArg Prod.snd he)
      exact ⟨(u,v),Prod.ext hu hv⟩
    rintro ⟨z,rfl⟩
    exact Prod.ext ((h _ _).mpr ⟨z.1,rfl⟩) ((h _ _).mpr ⟨z.2,rfl⟩)
  · intro j _ x
    rw [zero_add]
    cases j <;> rfl
  have hu : 0 < (Nat.card (ModRing K p)ˣ:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  refine Eq.trans ?_ (congrArg (fun z => ((p:ℝ)^(Module.finrank ℚ K) / (Nat.card (ModRing K p)ˣ:ℝ)) ^
    (Finset.univ : Finset Bool).card * z) (ind_prob (ModRing K p)).symm |>.trans ?_)
  · dsimp only
    rw [Finset.card_univ,Fintype.card_bool,card_modRing,Nat.cast_pow,←mul_pow]
    field_simp
  apply congrArg
  refine Finset.expect_congr rfl fun z _ => ?_
  by_cases hz : ∀ j ∈ (Finset.univ : Finset Bool), IsUnit (chooseBlock j z)
  · rw [ite_eq_left hz,ite_eq_left hz]
  rw [ite_eq_right hz,ite_eq_right hz]

private theorem projection_height (e : Coordinates K) {N : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (j : Bool) : FormHeight e (pairCoordinates e) N H 0
      (pairForm (K := K) (LinearMap.id : 𝓞 K →ₗ[𝓞 K] 𝓞 K) j) := by
  refine ⟨fun _ => by simpa using zero_le_one.trans hH,?_⟩
  intro i k
  let _ : DecidableEq (Fin dK ⊕ Fin dK) := Classical.typeDecidableEq _
  let f := pairCoordinates e
  let z := f.symm (Pi.single i 1)
  have hz (a) : |(f z a:ℝ)| ≤ H := by
    unfold z
    rw [AddEquiv.apply_symm_apply]
    by_cases h : a = i <;> simp [h,hH,zero_le_one.trans hH]
  cases j
  · exact hz (.inr k)
  exact hz (.inl k)

private theorem projection_kernel (K : Type) [Field K] [NumberField K]
    (j k : Bool) (hjk : j ≠ k) :
    let f := pairForm (K := K) (LinearMap.id : 𝓞 K →ₗ[𝓞 K] 𝓞 K)
    Finite (𝓞 K ⧸ LinearMap.range ((f j).domRestrict (LinearMap.ker (f k)))) := by
  have h := one_prime_index K (d := 1) one_pos
  have hh (f g : (𝓞 K × 𝓞 K) →ₗ[𝓞 K] 𝓞 K) : kernelImage ((1:ℕ):𝓞 K) f g =
      LinearMap.range (f.domRestrict (LinearMap.ker g)) := by
    rw [Nat.cast_one,kernelImage,one_smul,one_smul]
  unfold HasIndex at h
  simp only [hh] at h
  cases j <;> cases k
  · exact (hjk rfl).elim
  · exact h.2.2.1
  · exact h.1.2.1
  exact (hjk rfl).elim

private theorem square_error {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h : |x^2-y^2| ≤ t^2) : |x-y| ≤ t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith [mul_nonneg hy (sub_nonneg.mpr h)]


private theorem projection_sum (D : Finset (𝓞 K)) :
    (∑ x ∈ D ×ˢ D, ∏ j : Bool, principalMangoldt
      (0 + (pairForm (K := K) (LinearMap.id : 𝓞 K →ₗ[𝓞 K] 𝓞 K) j) x)) =
      (∑ x ∈ D, principalMangoldt x)^2 := by
  rw [sq,Finset.sum_product,Finset.sum_mul_sum]
  simp only [Fintype.prod_bool,zero_add]
  rfl

set_option maxHeartbeats 1000000 in
/-- Two independent copies avoid assuming a one-form version of the
asymptotic. Their local factors are one, even at ramified primes. -/
theorem KaiLinear.singleton {e : Coordinates K} (h : KaiLinear e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Ω : Set (Fin dK → ℝ),
      Convex ℝ Ω → MeasurableSet Ω → (∀ y ∈ Ω, ∀ i, |y i| ≤ N) →
      ∀ D : Finset (𝓞 K), (∀ x, x ∈ D ↔ (fun i => (e x i:ℝ)) ∈ Ω) →
      |(∑ x ∈ D, principalMangoldt x) - volume.real Ω * (dedekindZeta_residue K)⁻¹| ≤
        C * (N:ℝ)^dK / Real.log N ^ 2 := by
  obtain ⟨C,hC,h'⟩ := h 4 (by decide) (dK*2) 2
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  filter_upwards [h',eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with N hF hN hlog
  change 1 ≤ Real.log N at hlog
  intro Ω hconv hmeas hbox D hD
  have hd : Fintype.card (Fin dK ⊕ Fin dK) = dK*2 := by simp [mul_two]
  have hd' : 2 ≤ Fintype.card (Fin dK ⊕ Fin dK) := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    omega
  obtain ⟨hmeas',hvol⟩ := pairBody_volume hmeas
  have hS : (Finset.univ : Finset Bool).card = 2 := by simp
  have hL := hF _ _ _ (pairCoordinates e) hd' hd.le Finset.univ hS.ge hS.le
    (fun _ : Bool => (0:𝓞 K)) (pairForm (K := K) (LinearMap.id : 𝓞 K →ₗ[𝓞 K] 𝓞 K))
    (fun j _ => projection_height e (one_le_pow₀ hlog) j)
    (fun j _ k _ hjk => projection_kernel K j k hjk) _ (projection_factors K)
    _ (pairBody_convex hconv) hmeas' (pairBody_box hbox) _ (pairBody_integral e hD)
  rw [hd,projection_sum,hvol,hS,tprod_one,mul_one,←mul_pow,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < (N:ℝ)^(dK*2)),div_le_iff₀ (by positivity)] at hL
  refine square_error (Finset.sum_nonneg fun _ _ => mangoldt_nonneg K _)
    (mul_nonneg measureReal_nonneg (inv_nonneg.mpr (dedekindZeta_residue_pos K).le))
    (by positivity) (hL.trans_eq ?_)
  rw [div_pow,mul_pow,Real.sq_sqrt hC.le,pow_mul]
  ring

end SarnakK.PrimeClasses
