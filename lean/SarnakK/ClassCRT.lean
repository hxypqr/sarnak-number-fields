module

public import SarnakK.PrimeClasses

/-!
# From prime counts on the whole lattice to the fixed-class moments

The Chinese remainder theorem is applied to rational-prime ideals (p).
Each whole quotient is used, including at ramified primes. The resulting
affine parameterization counts every cube in the class exactly once.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses
open LocalFactor KaiForms Filter Topology
open scoped Classical BigOperators NumberField

variable {m w : ℕ}

def classModulus (w : ℕ) : ℕ := ∏ p : Small w, p.val

theorem classModulus_pos (w : ℕ) : 0 < classModulus w := by
  unfold classModulus
  exact Finset.prod_pos fun p _ => (small_prime p).pos

variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
private theorem coprime_cast (w : ℕ) :
    Pairwise (fun p q : Small w => IsCoprime (p.val : 𝓞 K) (q.val : 𝓞 K)) := by
  intro p q hpq
  have h := (Nat.coprime_primes (small_prime p) (small_prime q)).mpr
    (fun he => hpq (Subtype.ext he))
  simpa only [map_natCast] using h.isCoprime.map (Int.castRingHom (𝓞 K))

private theorem lift_coordinate (a : ∀ p : Small w, ModRing K p.val) :
    ∃ x : 𝓞 K, ∀ p : Small w, reduceMod K p.val x = a p := by
  let I (p : Small w) := Ideal.span ({(p.val : 𝓞 K)} : Set (𝓞 K))
  have hc : Pairwise (fun p q => IsCoprime (I p) (I q)) := by
    intro p q hpq
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (coprime_cast K w hpq)
  exact Ideal.pi_quotient_surjective (I := I) hc a

theorem same_coordinate (w : ℕ) (x y : 𝓞 K) :
    (∀ p : Small w, reduceMod K p.val x = reduceMod K p.val y) ↔
      ∃ z : 𝓞 K, x = y + (classModulus w : 𝓞 K) * z := by
  have hq : (classModulus w : 𝓞 K) = ∏ p : Small w, (p.val : 𝓞 K) := by
    rw [classModulus, Nat.cast_prod]
  constructor
  · intro h
    have hd (p : Small w) : (p.val : 𝓞 K) ∣ x - y :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (h p))
    obtain ⟨z, hz⟩ := Fintype.prod_dvd_of_coprime (s := fun p : Small w => (p.val : 𝓞 K))
      (coprime_cast K w) hd
    exact ⟨z, by rw [hq]; exact sub_eq_iff_eq_add'.mp hz⟩
  · rintro ⟨z, hz⟩ p
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    have hd : (p.val : 𝓞 K) ∣ (classModulus w : 𝓞 K) := by
      rw [hq]
      exact Finset.dvd_prod_of_mem (fun q : Small w => (q.val : 𝓞 K)) (Finset.mem_univ p)
    rw [hz, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left hd _

def cubeResidues (w : ℕ) (b : CubeSpace (𝓞 K) m) : Residues K w m :=
  fun p => (reduceMod K p.val b.1, fun i => reduceMod K p.val (b.2 i))

theorem simultaneous_lift (a : Residues K w m) :
    ∃ b : CubeSpace (𝓞 K) m, cubeResidues K w b = a := by
  obtain ⟨b, hb⟩ := lift_coordinate K (w := w) (fun p => (a p).1)
  choose d hd using fun i : Fin m => lift_coordinate K (w := w) (fun p => (a p).2 i)
  exact ⟨(b,d), funext fun p => Prod.ext (hb p) (funext fun i => hd i p)⟩

theorem same_cube (w : ℕ) (x b : CubeSpace (𝓞 K) m) :
    cubeResidues K w x = cubeResidues K w b ↔
      ∃ z : CubeSpace (𝓞 K) m, x = b + (classModulus w : 𝓞 K) • z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (same_coordinate K w x.1 b.1).mp
      (fun p => congrArg Prod.fst (congrFun h p))
    choose d hd using fun i : Fin m => (same_coordinate K w (x.2 i) (b.2 i)).mp
      (fun p => congrFun (congrArg Prod.snd (congrFun h p)) i)
    exact ⟨(z,d), Prod.ext hz (funext hd)⟩
  · rintro ⟨z, rfl⟩
    funext p
    refine Prod.ext ((same_coordinate K w _ b.1).mpr ⟨z.1,rfl⟩ p) ?_
    funext i
    exact (same_coordinate K w _ (b.2 i)).mpr ⟨z.2 i,rfl⟩ p

def parameters (B : Finset (𝓞 K)) (x : B × (Fin m → B)) : CubeSpace (𝓞 K) m :=
  ((x.1 : 𝓞 K), fun i => (x.2 i : 𝓞 K) - x.1)

theorem residueOf_iff (B : Finset (𝓞 K)) (x : B × (Fin m → B)) (b : CubeSpace (𝓞 K) m) :
    residueOf K w B m x = cubeResidues K w b ↔
      ∃ z : CubeSpace (𝓞 K) m, parameters K B x = b + (classModulus w : 𝓞 K) • z :=
  same_cube K w (parameters K B x) b

omit [NumberField K] in
theorem parameters_inj (B : Finset (𝓞 K)) :
    Function.Injective (parameters K (m := m) B) := by
  intro x y h
  have h₀ : (x.1 : 𝓞 K) = y.1 := congrArg Prod.fst h
  refine Prod.ext (Subtype.ext h₀) ?_
  funext i
  have hi : (x.2 i : 𝓞 K) - x.1 = (y.2 i : 𝓞 K) - y.1 := congrFun (congrArg Prod.snd h) i
  rw [h₀, sub_left_inj] at hi
  exact Subtype.ext hi

omit [NumberField K] in
theorem parameter_image (B : Finset (𝓞 K)) (y : CubeSpace (𝓞 K) m) :
    y ∈ (cubesIn B m).image (parameters K B) ↔ ∀ v, vertex (𝓞 K) v y ∈ B := by
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro h
    have h₀ : y.1 ∈ B := by
      simpa using (show y.1 + ∑ i ∈ (∅ : Finset (Fin m)), y.2 i ∈ B from h ∅)
    have hi (i : Fin m) : y.1 + y.2 i ∈ B := by
      simpa using (show y.1 + ∑ j ∈ ({i} : Finset (Fin m)), y.2 j ∈ B from h {i})
    let x : B × (Fin m → B) := (⟨y.1,h₀⟩, fun i => ⟨y.1 + y.2 i, hi i⟩)
    have he : parameters K B x = y := Prod.ext rfl (funext fun i => add_sub_cancel_left _ _)
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    rw [← he] at h
    exact h

theorem affine_inj (w : ℕ) (b : CubeSpace (𝓞 K) m) :
    Function.Injective (fun z : CubeSpace (𝓞 K) m => b + (classModulus w : 𝓞 K) • z) := by
  have hq : (classModulus w : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (classModulus_pos w).ne'
  intro x y h
  have he : (classModulus w : 𝓞 K) • x = (classModulus w : 𝓞 K) • y := add_left_cancel h
  refine Prod.ext (mul_left_cancel₀ hq (congrArg Prod.fst he)) ?_
  funext i
  exact mul_left_cancel₀ hq (congrFun (congrArg Prod.snd he) i)

def latticeDomain (B : Finset (𝓞 K)) (w : ℕ) (b : CubeSpace (𝓞 K) m) :
    Finset (CubeSpace (𝓞 K) m) :=
  ((cubesIn B m).image (parameters K B)).preimage
    (fun z => b + (classModulus w : 𝓞 K) • z) (affine_inj K w b).injOn

theorem mem_latticeDomain (B : Finset (𝓞 K)) (w : ℕ) (b z : CubeSpace (𝓞 K) m) :
    z ∈ latticeDomain K B w b ↔
      ∀ v, vertex (𝓞 K) v (b + (classModulus w : 𝓞 K) • z) ∈ B := by
  rw [latticeDomain, Finset.mem_preimage, parameter_image]

/-- No residue test remains in this sum. All constraints on the new
variables are the box constraints on the scaled affine forms. -/
def latticeMoment (B : Finset (𝓞 K)) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) : ℝ :=
  (∑ z ∈ latticeDomain K B w b, ∏ v ∈ S,
    principalMangoldt (vertex (𝓞 K) v (b + (classModulus w : 𝓞 K) • z))) /
    (cubesIn B m).card

theorem primeClassMoment_eq_lattice (B : Finset (𝓞 K)) (w : ℕ)
    (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m) :
    primeClassMoment K B S (cubeResidues K w b) = latticeMoment K B w S b := by
  let T := (cubesIn B m).filter (fun x => residueOf K w B m x = cubeResidues K w b)
  let A := fun z : CubeSpace (𝓞 K) m => b + (classModulus w : 𝓞 K) • z
  let F := fun y : CubeSpace (𝓞 K) m => ∏ v ∈ S, principalMangoldt (vertex (𝓞 K) v y)
  have he : T.image (parameters K B) = (latticeDomain K B w b).image A := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
      obtain ⟨z, hz⟩ := (residueOf_iff K B x b).mp h₂
      refine Finset.mem_image.mpr ⟨z, Finset.mem_preimage.mpr ?_, hz.symm⟩
      exact Finset.mem_image.mpr ⟨x,h₁,hz⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp (Finset.mem_preimage.mp hz)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨hx, (residueOf_iff K B x b).mpr ⟨z,hxz⟩⟩, hxz⟩
  rw [primeClassMoment, latticeMoment, ← Finset.sum_filter]
  refine congrArg (fun u : ℝ => u / (cubesIn B m).card) ?_
  calc
    _ = ∑ y ∈ T.image (parameters K B), F y :=
      (Finset.sum_image (f := F) (s := T) (parameters_inj K B).injOn).symm
    _ = ∑ y ∈ (latticeDomain K B w b).image A, F y := by rw [he]
    _ = _ := Finset.sum_image (f := F) (affine_inj K w b).injOn

/-- The local density of the affine system after changing variables. -/
def latticeFactor (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m)
    (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    classBeta (classModulus w : ModRing K p)
      (reduceMod K p b.1, fun i => reduceMod K p (b.2 i)) S
  else 1

private theorem modulus_zero (p : ℕ) : (p : ModRing K p) = 0 := by
  rw [← map_natCast (reduceMod K p)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem latticeFactor_tail (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m)
    {p : ℕ} (hpw : w < p) : latticeFactor K w S b p = primeFactor K S p := by
  by_cases hp : p.Prime
  · let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    have hd : p.Coprime (classModulus w) := by
      unfold classModulus
      refine Nat.coprime_prod_right_iff.mpr fun q _ => ?_
      have hq : q.val < w + 1 := Finset.mem_range.mp (Finset.mem_filter.mp q.property).1
      exact (Nat.coprime_primes hp (small_prime q)).mpr (by omega)
    have hbez := Nat.gcd_eq_gcd_ab p (classModulus w)
    rw [hd.gcd_eq_one] at hbez
    have he := congrArg (fun z : ℤ => (z : ModRing K p)) hbez
    push_cast at he
    rw [modulus_zero K p, zero_mul, zero_add] at he
    have hu : IsUnit (classModulus w : ModRing K p) :=
      isUnit_iff_exists_inv.mpr ⟨_, he.symm⟩
    rw [latticeFactor, dite_eq_left hp, primeFactor, dite_eq_left hp]
    exact classBeta_of_unit hu _ _
  · simp [latticeFactor, primeFactor, hp]

private theorem latticeFactor_head (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) :
    (∏ p ∈ Finset.range (w+1), latticeFactor K w S b p) =
      factor K S (cubeResidues K w b) := by
  let t := (Finset.range (w+1)).filter Nat.Prime
  have he : (∏ p ∈ t, latticeFactor K w S b p) =
      ∏ p ∈ Finset.range (w+1), latticeFactor K w S b p :=
    Finset.prod_subset (Finset.filter_subset _ _) fun p hp hnot => by
      have hn : ¬p.Prime := fun h => hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
      simp [latticeFactor, hn]
  rw [← he, ← Finset.prod_attach t (latticeFactor K w S b)]
  unfold factor
  refine Finset.prod_congr rfl fun p _ => ?_
  let _ : Fintype (ModRing K p.val) := @Fintype.ofFinite _ (modRing_finite K (small_prime p).pos)
  have hd : p.val ∣ classModulus w :=
    Finset.dvd_prod_of_mem (fun q : Small w => q.val) (Finset.mem_univ p)
  rw [latticeFactor, dite_eq_left (small_prime p)]
  exact classBeta_of_dvd (modulus_zero K p.val) hd _ _

theorem latticeFactor_product (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m) :
    (∏' p, latticeFactor K w S b p) =
      factor K S (cubeResidues K w b) * eulerTail K S w := by
  have ht : (fun n : ℕ => latticeFactor K w S b (n + (w + 1))) =
      fun n : ℕ => primeFactor K S (n + (w + 1)) :=
    funext fun _ => latticeFactor_tail K w S b (by omega)
  have hm : Multipliable (fun n : ℕ => latticeFactor K w S b (n + (w + 1))) := by
    rw [ht]
    exact multipliable_primeFactor_tail K S w
  unfold eulerTail
  rw [← Multipliable.prod_mul_tprod_nat_mul' (f := latticeFactor K w S b) (k := w+1) hm,
    latticeFactor_head, ht]

/-- The remaining analytic input is a lattice count for the scaled affine
forms with the local factors computed from those very same forms. -/
def KaiLatticeInput (B : ℝ → Finset (𝓞 K)) (m : ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m),
    Tendsto (fun P => latticeMoment K (B P) w S b) atTop
      (𝓝 ((NumberField.dedekindZeta_residue K)⁻¹ ^ S.card *
        (∏' p, latticeFactor K w S b p) /
        (classModulus w : ℝ) ^ (Module.finrank ℚ K * (m+1))))

theorem classes_of_lattice (B : ℝ → Finset (𝓞 K)) (m : ℕ) (h : KaiLatticeInput K B m) :
    KaiClassInput K B m := by
  intro w hw S a
  obtain ⟨b, rfl⟩ := simultaneous_lift K a
  have ht := h w hw S b
  rw [latticeFactor_product, ← mul_assoc] at ht
  simp only [primeClassMoment_eq_lattice, card_residues, Nat.cast_pow]
  exact ht

theorem prime_boxes_of_lattice (B : ℝ → Finset (𝓞 K)) (m : ℕ) (hm : 2 ≤ m)
    (h : KaiLatticeInput K B m) :
    Tendsto (fun w => limsup (fun P => boxUniformity (B P) m
      (fun x => principalMangoldt x - primeModel K w x)) atTop) atTop (𝓝 0) :=
  prime_boxes_of_classes K B m hm (classes_of_lattice K B m h)

end SarnakK.PrimeClasses
