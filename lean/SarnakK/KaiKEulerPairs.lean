module

public import SarnakK.KaiKSimultaneous

/-!
# Pairwise independence of the reductions of Kai's affine maps

Outside primes dividing a kernel index, one can translate the input to
add any prescribed residue to one form while keeping another form fixed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {d t p : ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "Maps" => Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K

theorem cast_zero (K : Type) [Field K] [NumberField K] (p : ℕ) :
    (p : ModRing K p) = 0 := by
  rw [← map_natCast (reduceMod K p)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- A sublattice of finite index maps onto the whole residue ring when
the index is prime to the modulus. -/
theorem onto_of_coprime (S : Submodule ℤ (𝓞 K))
    (h : p.Coprime (Nat.card (𝓞 K ⧸ S))) (a : ModRing K p) :
    ∃ x ∈ S, reduceMod K p x = a := by
  let q := Nat.card (𝓞 K ⧸ S)
  have hu : IsUnit (q : ModRing K p) := by
    have hc := h.symm.isCoprime.map (Int.castRingHom (ModRing K p))
    simpa only [Int.coe_castRingHom,Int.cast_natCast,cast_zero,
      isCoprime_zero_right] using hc
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (b*a)
  refine ⟨q • x,?_,?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero,← S.mkQ_apply,map_nsmul]
    exact card_nsmul_eq_zero'
  rw [map_nsmul,nsmul_eq_mul,show reduceMod K p x = b*a from hx,← mul_assoc,hb,one_mul]

def residueForm (p : ℕ) (b : 𝓞 K) (L : (Fin d → ℤ) →ₗ[ℤ] 𝓞 K)
    (z : Fin d → ZMod p) : ModRing K p := reduceMod K p (b + L (lift z))

theorem residueForm_shift [NeZero p] (b : 𝓞 K) (L : (Fin d → ℤ) →ₗ[ℤ] 𝓞 K)
    (z : Fin d → ZMod p) (v : Fin d → ℤ) :
    residueForm p b L (z + fun i => (v i : ZMod p)) =
      residueForm p b L z + reduceMod K p (L v) := by
  let w := z + fun i => (v i : ZMod p)
  have h (i : Fin d) : (p:ℤ) ∣ lift w i - (lift z + v) i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (by simp [w,lift])
  choose y hy using h
  have he : lift w = lift z + v + p • y := by
    ext i
    rw [Pi.add_apply _ (p • y),Pi.smul_apply,nsmul_eq_mul]
    exact sub_eq_iff_eq_add'.mp (hy i)
  change reduceMod K p (b + L (lift w)) = _
  rw [he,map_add L,map_add L,map_nsmul,map_add,map_add,map_add,map_nsmul,
    nsmul_eq_mul,cast_zero,zero_mul,add_zero,← add_assoc]
  simp [residueForm]

def GoodPrime (L : Maps) (p : ℕ) : Prop :=
  ∀ j k, j ≠ k → p.Coprime
    (Nat.card (𝓞 K ⧸ LinearMap.range ((L j).domRestrict (LinearMap.ker (L k)))))

omit [NumberField K] in
theorem eventually_good (L : Maps) (hL : ∀ j k, j ≠ k →
    Finite (𝓞 K ⧸ LinearMap.range ((L j).domRestrict (LinearMap.ker (L k))))) :
    ∀ᶠ p : ℕ in atTop, p.Prime → GoodPrime L p := by
  suffices ∀ᶠ p : ℕ in atTop, ∀ j k, j ≠ k → p.Prime → p.Coprime
      (Nat.card (𝓞 K ⧸ LinearMap.range ((L j).domRestrict (LinearMap.ker (L k))))) by
    exact this.mono fun p hp h j k hne => hp j k hne h
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases hjk : j = k
  · exact Eventually.of_forall fun _ hne => (hne hjk).elim
  let _ := hL j k hjk
  let n := Nat.card (𝓞 K ⧸ LinearMap.range ((L j).domRestrict (LinearMap.ker (L k))))
  filter_upwards [eventually_gt_atTop n] with p hp _ hp'
  exact hp'.coprime_iff_not_dvd.mpr (fun h => hp.not_ge (Nat.le_of_dvd Nat.card_pos h))

/-- Pairwise independence in the form of an identity against all tests. -/
theorem GoodPrime.pair {L : Maps} [NeZero p] [Fintype (ModRing K p)] (h : GoodPrime L p)
    (b : Fin t → 𝓞 K) {j k : Fin t} (hjk : j ≠ k) (f g : ModRing K p → ℝ) :
    (𝔼 z, f (residueForm p (b j) (L j) z) * g (residueForm p (b k) (L k) z)) =
      (𝔼 a, f a) * (𝔼 a, g a) := by
  let F (i : Fin t) := residueForm p (b i) (L i)
  have aux (j k : Fin t) (hne : j ≠ k) (f g : ModRing K p → ℝ) :
      (𝔼 z, f (F j z) * g (F k z)) = (𝔼 a, f a) * (𝔼 z, g (F k z)) := by
    have hshift (a : ModRing K p) :
        (𝔼 z, f (F j z) * g (F k z)) = 𝔼 z, f (F j z + a) * g (F k z) := by
      obtain ⟨x,⟨v,hv⟩,hx⟩ := onto_of_coprime _ (h j k hne) a
      change L j v.val = x at hv
      have hv' := LinearMap.mem_ker.mp v.property
      have he := Fintype.expect_equiv (Equiv.addRight (fun i => (v.val i : ZMod p)))
        (fun z => f (F j z + a) * g (F k z)) (fun z => f (F j z) * g (F k z))
        (fun z => by simp only [Equiv.coe_addRight,F,residueForm_shift,hv,hv',hx,map_zero,add_zero])
      exact he.symm
    have he (y : ModRing K p) : (𝔼 a, f (y+a)) = 𝔼 a, f a :=
      Fintype.expect_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)
    rw [← Fintype.expect_const (ι := ModRing K p) (𝔼 z, f (F j z) * g (F k z))]
    conv_lhs => arg 2; ext a; rw [hshift a]
    rw [Finset.expect_comm]
    simp only [← Finset.expect_mul,he,← Finset.mul_expect]
  have hg := aux k j hjk.symm g (fun _ => 1)
  simp only [mul_one,Fintype.expect_const] at hg
  exact (aux j k hjk f g).trans (congrArg _ hg)

end SarnakK.PrimeClasses.Kai
