module

public import SarnakK.KaiKBasis

/-!
# Canonical prime residue spaces in Kai's simultaneous prime counts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable {K E I J : Type} [Field K] [NumberField K] [AddCommGroup E] [Module (𝓞 K) E]
  [Fintype I]
local notation "dK" => Module.finrank ℚ K

namespace Kai

variable {d t p : ℕ}

/-- Pull an integral linear map back to the free abelian input lattice. -/
def pull (f : E ≃+ (Fin d → ℤ)) (L : E →ₗ[𝓞 K] 𝓞 K) :
    (Fin d → ℤ) →ₗ[ℤ] 𝓞 K :=
  (L.toAddMonoidHom.comp f.symm.toAddMonoidHom).toIntLinearMap

omit [NumberField K] in
/-- Forgetting the extra module structure and pulling the two maps back
to the standard input lattice does not change the cokernel as a set. -/
theorem pull_finite (f : E ≃+ (Fin d → ℤ)) (L M : E →ₗ[𝓞 K] 𝓞 K)
    (h : Finite (𝓞 K ⧸ LinearMap.range (L.domRestrict (LinearMap.ker M)))) :
    Finite (𝓞 K ⧸ LinearMap.range
      ((pull f L).domRestrict (LinearMap.ker (pull f M)))) := by
  have hi : LinearMap.range ((pull f L).domRestrict (LinearMap.ker (pull f M))) =
      (LinearMap.range (L.domRestrict (LinearMap.ker M))).restrictScalars ℤ := by
    ext y
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨⟨f.symm x.val,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩,hx⟩
    · rintro ⟨x,hx⟩
      refine ⟨⟨f x.val,LinearMap.mem_ker.mpr ?_⟩,?_⟩
      · change M (f.symm (f x.val)) = 0
        rw [f.symm_apply_apply]
        exact LinearMap.mem_ker.mp x.property
      · change L (f.symm (f x.val)) = y
        rw [f.symm_apply_apply]
        exact hx
  rw [hi]
  exact h

/-- Least nonnegative representatives in every input coordinate. -/
def lift (x : Fin d → ZMod p) : Fin d → ℤ := fun i => (x i).val

private theorem cast_lift [NeZero p] (x : Fin d → ZMod p) :
    (fun i => (lift x i : ZMod p)) = x := by
  ext i
  simp [lift]

omit [NumberField K] in
private theorem same_fibre (f : E ≃+ (Fin d → ℤ)) (x y : E) :
    (fun i => (f x i : ZMod p)) = (fun i => (f y i : ZMod p)) ↔
      ∃ z, x = y + (p : 𝓞 K) • z := by
  constructor
  · intro h
    have h' (i : Fin d) : (p:ℤ) ∣ f x i - f y i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (congrFun h.symm i)
    choose z hz using h'
    refine ⟨f.symm z,f.injective ?_⟩
    rw [map_add,Nat.cast_smul_eq_nsmul,map_nsmul,f.apply_symm_apply]
    ext i
    rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
    exact sub_eq_iff_eq_add'.mp (hz i)
  rintro ⟨z,rfl⟩
  rw [map_add,Nat.cast_smul_eq_nsmul,map_nsmul]
  ext i
  simp [nsmul_eq_mul]

omit [NumberField K] in
/-- Any finite model of the input quotient is canonically identified
with the coordinate lattice modulo p, including nonsplit primes. -/
theorem residue_equiv (f : E ≃+ (Fin d → ℤ)) {Z : Type} [NeZero p]
    (r : E → Z) (hr : Function.Surjective r)
    (hr' : ∀ x y, r x = r y ↔ ∃ z : E, x = y + (p : 𝓞 K) • z) :
    ∃ e : (Fin d → ZMod p) ≃ Z, ∀ x, e x = r (f.symm (lift x)) := by
  let g (x : Fin d → ZMod p) := r (f.symm (lift x))
  have hg (x : Fin d → ZMod p) (y : E) : g x = r y ↔ x = (fun i => (f y i : ZMod p)) := by
    unfold g
    rw [hr',← same_fibre f,f.apply_symm_apply,cast_lift]
  have hbij : Function.Bijective g := by
    constructor
    · intro x y he
      have h := (hg x (f.symm (lift y))).mp he
      rwa [f.apply_symm_apply,cast_lift] at h
    intro z
    obtain ⟨y,rfl⟩ := hr z
    exact ⟨_,(hg _ y).mpr rfl⟩
  exact ⟨Equiv.ofBijective _ hbij,fun _ => rfl⟩

/-- The factor of Theorem 12.1 for the unit ideal. -/
def factor (b : Fin t → 𝓞 K) (L : Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : NeZero p := ⟨hp.ne_zero⟩
    ((p:ℝ)^dK / (Nat.card (ModRing K p)ˣ:ℝ)) ^ t *
      𝔼 z : Fin d → ZMod p,
        if ∀ j, IsUnit (reduceMod K p (b j + L j (lift z))) then (1:ℝ) else 0
  else 1

theorem factors_eq (f : E ≃+ (Fin d → ℤ))
    {s : Finset J} {b : J → 𝓞 K} {L : J → E →ₗ[𝓞 K] 𝓞 K} {β : ℕ → ℝ}
    (h : FormDensities s b L β) :
    β = factor (fun j => b (s.equivFin.symm j))
      (fun j => pull f (L (s.equivFin.symm j))) := by
  funext p
  by_cases hp : p.Prime
  · let _ : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨Z,_,r,hr,hr',φ,hφ,hβ⟩ := h.2 p hp
    obtain ⟨e,he⟩ := residue_equiv f r hr hr'
    rw [hβ,factor,dite_eq_left hp]
    congr 1
    symm
    refine Fintype.expect_equiv e _ _ fun z => ?_
    rw [he]
    apply if_congr _ rfl rfl
    constructor
    · intro hu j hj
      rw [hφ j hj]
      have ht := hu (s.equivFin ⟨j,hj⟩)
      rw [s.equivFin.symm_apply_apply] at ht
      exact ht
    · intro hu j
      have ht := hu _ (s.equivFin.symm j).property
      rw [hφ _ (s.equivFin.symm j).property] at ht
      exact ht
  rw [h.1 p hp,factor,dite_eq_right hp]

end Kai
end SarnakK.PrimeClasses
