module

public import SarnakK.BoxReplacement
public import SarnakK.LatticeMean

/-!
# Lifting bounded lattice words for prime replacement

Each nonzero slope may use its own enclosing box. The lift works for all
vertical weights simultaneously, so the prime and model sums have the
same horizontal factors. Only the zero slope uses the small word box.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField Classical BigOperators

variable {G R ι : Type} [CommRing G] [CommRing R] [Fintype R]

theorem lattice_lift {ρ : G →+* R}
    (s : Finset ι) (j : ι) (hj : j ∈ s) (a : ι → G) (ha : a j = 0)
    (A B : Finset G) (hA : PreservesDiff A ρ.toAddMonoidHom)
    (hB : PreservesDiff B ρ.toAddMonoidHom)
    (D : ι → Finset G) (hD : ∀ k ∈ s.erase j, PreservesDiff (D k) ρ.toAddMonoidHom)
    (hsite : ∀ k ∈ s.erase j, ∀ y ∈ A, ∀ x ∈ B, x + a k * y ∈ D k)
    (f : ι → G → ℂ) (hf : ∀ k ∈ s, ∀ x, ‖f k x‖ ≤ 1) :
    ∃ W : ι → R → ℂ, (∀ k ∈ s, ∀ x, ‖W k x‖ ≤ 1) ∧
      W j = extendZero B ρ.toAddMonoidHom (f j) ∧
      ∀ P : G → ℂ, residueMean s (fun k => ρ (a k)) W (extendZero A ρ.toAddMonoidHom P) =
        (∑ y ∈ A, P y * ∑ x ∈ B, ∏ k ∈ s, f k (x + a k * y)) / (Fintype.card R : ℂ) ^ 2 := by
  let W (k : ι) := extendZero (if k = j then B else D k) ρ.toAddMonoidHom (f k)
  have hjW : W j = extendZero B ρ.toAddMonoidHom (f j) := by simp [W]
  refine ⟨W, fun k hk x => extendZero_norm_le (B := if k = j then B else D k)
    (ρ := ρ.toAddMonoidHom) (f k) (fun t _ => hf k hk t) x, hjW, fun P => ?_⟩
  refine residueMean_lattice s j hj a ha A B hA hB P f W hjW ?_
  intro k hk y hy x hx
  unfold W
  rw [ite_eq_right (Finset.mem_erase.mp hk).1]
  exact extendZero_apply (hD k hk) (f k) (hsite k hk y hy x hx)

variable {K : Type} [Field K] [NumberField K]

private theorem slope_cost (e : Coordinates K) (s : Finset ι) (a : ι → 𝓞 K) :
    ∃ C : ℕ, ∀ k ∈ s, ∀ H : ℕ, ∀ y : 𝓞 K, (∀ i, (e y i).natAbs ≤ H) →
      ∀ i, (e (a k * y) i).natAbs ≤ C * H := by
  let u (j : Fin (Module.finrank ℚ K)) := e.symm (Pi.single j 1)
  let cost (k : ι) (i : Fin (Module.finrank ℚ K)) :=
    ∑ j, (e (a k * u j) i).natAbs
  let C := s.sup fun k => Finset.univ.sup (cost k)
  refine ⟨C, fun k hk H y hy i => ?_⟩
  have hC : cost k i ≤ C :=
    (Finset.le_sup (f := cost k) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun l => Finset.univ.sup (cost l)) hk)
  refine le_trans ?_ (Nat.mul_le_mul_right H hC)
  let F : 𝓞 K →+ ℤ :=
    { toFun := fun z => e (a k * z) i
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  have hy' : y = ∑ j, (e y j) • u j := by
    apply e.injective
    funext l
    simp only [map_sum, map_zsmul, Finset.sum_apply, u, AddEquiv.apply_symm_apply,
      Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    simp
  have he : F y = ∑ j, e y j * F (u j) := by
    conv_lhs => rw [hy', map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    simp [zsmul_eq_mul]
  change (F y).natAbs ≤ (∑ j, (F (u j)).natAbs) * H
  rw [he, Finset.sum_mul]
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm, Nat.cast_mul, Int.natCast_natAbs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (hy j)

private theorem diff_radius (e : Coordinates K) (T : Finset (𝓞 K)) {H q : ℕ}
    (hq : 4 * H ≤ q) (hT : ∀ x ∈ T, ∀ i, (e x i).natAbs < H) :
    PreservesDiff T (reduceMod K q).toAddMonoidHom := by
  refine preservesDiff_of_bound e T (fun _ => -(H : ℤ)) (H := 2 * H) (by omega) ?_
  intro x hx i
  have := hT x hx i
  omega

/-- A single prime modulus of size comparable to the lattice radius suffices
for all the sites, vertical weights and words. The constant is independent of
the radius and both finite windows. -/
theorem prime_lattice_lift (e : Coordinates K) (s : Finset ι) (j : ι) (hj : j ∈ s)
    (a : ι → 𝓞 K) (ha : a j = 0) (hinj : Set.InjOn a ↑s) :
    ∃ c : ℕ, 0 < c ∧ ∀ H : ℕ, 0 < H →
      ∃ q : ℕ, q.Prime ∧ c * H < q ∧ q ≤ 2 * (c * H) ∧
        (∀ k ∈ s.erase j, IsUnit (reduceMod K q (a j) - reduceMod K q (a k))) ∧
        ∀ (A B : Finset (𝓞 K)), (∀ y ∈ A, ∀ i, (e y i).natAbs < H) →
          (∀ x ∈ B, ∀ i, (e x i).natAbs < H) →
          PreservesDiff A (reduceMod K q).toAddMonoidHom ∧
          PreservesDiff B (reduceMod K q).toAddMonoidHom ∧
          ∀ [Fintype (ModRing K q)] (f : ι → 𝓞 K → ℂ), (∀ k ∈ s, ∀ x, ‖f k x‖ ≤ 1) →
            ∃ W : ι → ModRing K q → ℂ, (∀ k ∈ s, ∀ x, ‖W k x‖ ≤ 1) ∧
              W j = extendZero B (reduceMod K q).toAddMonoidHom (f j) ∧
              ∀ P : 𝓞 K → ℂ, residueMean s (fun k => reduceMod K q (a k)) W
                (extendZero A (reduceMod K q).toAddMonoidHom P) =
                (∑ y ∈ A, P y * ∑ x ∈ B, ∏ k ∈ s, f k (x + a k * y)) /
                  (Fintype.card (ModRing K q) : ℂ) ^ 2 := by
  obtain ⟨C, hC⟩ := slope_cost e s a
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (eventually_pair_forms s a (fun _ hi _ hk hne he => hne (hinj hi hk he)))
  let c := 4 * (C + 1) + n
  have hc : 0 < c := by unfold c; omega
  refine ⟨c, hc, fun H hH => ?_⟩
  obtain ⟨q, hp, hq, hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (c * H) (by positivity)
  have hcH : c ≤ c * H := by simpa using Nat.mul_le_mul_left c (show 1 ≤ H from hH)
  have hnq : n ≤ q := le_trans (by unfold c; omega : n ≤ c) (hcH.trans hq.le)
  refine ⟨q, hp, hq, hq', ?_, ?_⟩
  · intro k hk
    obtain ⟨hkj, hks⟩ := Finset.mem_erase.mp hk
    exact ((hn q hnq hp).2 j hj k hks (Ne.symm hkj)).1
  intro A B hA hB
  have hbig : 4 * ((C + 1) * H) ≤ q := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right H (Nat.le_add_right _ n)).trans hq.le
  have hbase : 4 * H ≤ q := by rw [add_mul, one_mul] at hbig; omega
  have hA' := diff_radius e A hbase hA
  have hB' := diff_radius e B hbase hB
  refine ⟨hA', hB', ?_⟩
  intro _ f hf
  let D (k : ι) := (B ×ˢ A).image fun p => p.1 + a k * p.2
  refine lattice_lift s j hj a ha A B hA' hB' D ?_ ?_ f hf
  · intro k hk
    refine diff_radius e _ hbig ?_
    intro z hz i
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have h₁ := hA y hy
    have h₂ := hB x hx i
    have h₃ := hC k (Finset.mem_of_mem_erase hk) H y (fun l => (h₁ l).le) i
    change (e (x + a k * y) i).natAbs < (C + 1) * H
    rw [map_add, Pi.add_apply, add_mul, one_mul]
    omega
  · exact fun _ _ y hy x hx => Finset.mem_image.mpr
      ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩

end SarnakK
