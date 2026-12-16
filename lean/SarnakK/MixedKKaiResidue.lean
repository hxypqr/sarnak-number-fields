module

public import SarnakK.MixedKKaiBoundary

/-!
# Simultaneous cube classes for arbitrary finite sets of rational primes

The modulus contains precisely the primes selected in a truncated
inclusion-exclusion term.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable (K : Type) [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


variable {I : Type} [Fintype I]

def modCube (p : ℕ) (z : CubeSpace (𝓞 K) m) : CubeSpace (ModRing K p) m :=
  (reduceMod K p z.1,fun j => reduceMod K p (z.2 j))

abbrev Systems (p : I → ℕ) (m : ℕ) := ∀ i, CubeSpace (ModRing K (p i)) m

def system (p : I → ℕ) (z : CubeSpace (𝓞 K) m) : Systems K p m :=
  fun i => modCube K (p i) z

variable {p : I → ℕ} (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
include hp hi

omit [Fintype I] [NumberField K] in
theorem coprime_system :
    Pairwise (fun i j => IsCoprime (p i : 𝓞 K) (p j : 𝓞 K)) := by
  intro i j hij
  have h := (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne hij)
  simpa only [map_natCast] using h.isCoprime.map (Int.castRingHom (𝓞 K))

theorem coordinate_lift (a : ∀ i, ModRing K (p i)) :
    ∃ x : 𝓞 K, ∀ i, reduceMod K (p i) x = a i := by
  let J (i : I) := Ideal.span ({(p i : 𝓞 K)} : Set (𝓞 K))
  have hc : Pairwise (fun i j => IsCoprime (J i) (J j)) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (coprime_system K hp hi hij)
  exact Ideal.pi_quotient_surjective (I:=J) hc a

theorem coordinate_class (x y : 𝓞 K) :
    (∀ i, reduceMod K (p i) x = reduceMod K (p i) y) ↔
    ∃ z : 𝓞 K, x = y + ((∏ i, p i : ℕ):𝓞 K)*z := by
  rw [Nat.cast_prod]
  constructor
  · intro h
    have hd (i : I) : (p i : 𝓞 K) ∣ x-y :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (h i))
    obtain ⟨z,hz⟩ := Fintype.prod_dvd_of_coprime (s:=fun i => (p i : 𝓞 K))
      (coprime_system K hp hi) hd
    exact ⟨z,sub_eq_iff_eq_add'.mp hz⟩
  rintro ⟨z,rfl⟩ i
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_)
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun j => (p j : 𝓞 K))
    (Finset.mem_univ i)) _

theorem system_class (a : Systems K p m) :
    ∃ y : CubeSpace (𝓞 K) m, ∀ x : CubeSpace (𝓞 K) m, system K p x = a ↔
      ∃ z : CubeSpace (𝓞 K) m, x = y + ((∏ i, p i : ℕ):𝓞 K) • z := by
  obtain ⟨b,hb⟩ := coordinate_lift K hp hi (fun i => (a i).1)
  choose t ht using fun j : Fin m => coordinate_lift K hp hi (fun i => (a i).2 j)
  refine ⟨(b,t),fun x => ?_⟩
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (coordinate_class K hp hi x.1 b).mp
      (fun i => (congrArg Prod.fst (congrFun h i)).trans (hb i).symm)
    choose d hd using fun j : Fin m => (coordinate_class K hp hi (x.2 j) (t j)).mp
      (fun i => (congrFun (congrArg Prod.snd (congrFun h i)) j).trans (ht j i).symm)
    exact ⟨(z,d),Prod.ext hz (funext hd)⟩
  rintro ⟨z,rfl⟩
  funext i
  refine Prod.ext (((coordinate_class K hp hi _ b).mpr ⟨z.1,rfl⟩ i).trans (hb i)) ?_
  funext j
  exact ((coordinate_class K hp hi _ (t j)).mpr ⟨z.2 j,rfl⟩ i).trans (ht j i)

omit hp hi in
theorem modulus_inj (M : ℕ) (hM : 0 < M) (y : CubeSpace (𝓞 K) m) :
    Function.Injective (fun z : CubeSpace (𝓞 K) m => y + (M:𝓞 K) • z) := by
  have h : (M : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  intro x z hx
  have he : (M : 𝓞 K) • x = (M:𝓞 K) • z := add_left_cancel hx
  refine Prod.ext (mul_left_cancel₀ h (congrArg Prod.fst he)) ?_
  funext j
  exact mul_left_cancel₀ h (congrFun (congrArg Prod.snd he) j)

theorem class_error (e : Coordinates K) (b : CubeSpace (𝓞 K) m)
    {N : ℕ} (hN : (classModulus w:ℝ)*↑(∏ i, p i)*(m+1) < N)
    (a : Systems K p m) :
    let U := latticeDomain K (centredBox e N) w b
    let M := (↑(∏ i, p i):ℝ)
    let V := volume.real (classBody e w b N)
    |((U.filter fun x => system K p x = a).card:ℝ) - V/M^(dK*(m+1))| ≤
      V/M^(dK*(m+1)) * (loss dK m * ((classModulus w:ℝ)*M) / N) := by
  intro U M V
  obtain ⟨y,hy⟩ := system_class K hp hi a
  have hM : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (hp i).pos
  let g (z : CubeSpace (𝓞 K) m) := y + ((∏ i, p i : ℕ):𝓞 K) • z
  have hg : Function.Injective g := modulus_inj K _ hM y
  let D := U.preimage g hg.injOn
  have he : U.filter (fun x => system K p x = a) = D.image g := by
    ext x
    rw [Finset.mem_filter,hy,Finset.mem_image]
    constructor
    · rintro ⟨hx,z,rfl⟩
      exact ⟨z,Finset.mem_preimage.mpr hx,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨Finset.mem_preimage.mp hz,z,rfl⟩
  rw [he,Finset.card_image_of_injective _ hg]
  exact shifted_error e b y hM hN D (fun _ => Finset.mem_preimage)

end SarnakK.PrimeClasses.Kai
