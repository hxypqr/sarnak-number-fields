module

public import SarnakK.ClassCRT
public import SarnakK.UniformResidue
public import SarnakK.CubeCount

/-!
# Equidistribution of unweighted cubes in every fixed class

A cube leaving the window under translation has at least one lost
vertex. That vertex together with its neighbours determines the entire
cube. This transfers the boundary estimate on the original window to
the space of all origins and increments, without assuming independence
of the vertices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses
open LocalFactor KaiForms Filter Topology MeasureTheory Metric
open scoped Classical BigOperators NumberField

variable {m w : ℕ} {K : Type} [Field K]

private def adjacent (v : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  if i ∈ v then v.erase i else insert i v

private theorem around_inj (v : Finset (Fin m)) :
    Function.Injective (fun y : CubeSpace (𝓞 K) m =>
      (vertex (𝓞 K) v y, fun i => vertex (𝓞 K) (adjacent v i) y)) := by
  intro x y h
  have h₀ : vertex (𝓞 K) v x = vertex (𝓞 K) v y := congrArg Prod.fst h
  have ht : x.2 = y.2 := by
    funext i
    have hi : vertex (𝓞 K) (adjacent v i) x = vertex (𝓞 K) (adjacent v i) y :=
      congrFun (congrArg Prod.snd h) i
    by_cases hv : i ∈ v
    · have he (z : CubeSpace (𝓞 K) m) :
          vertex (𝓞 K) v z = vertex (𝓞 K) (adjacent v i) z + z.2 i := by
        rw [adjacent, ite_eq_left hv]
        change z.1 + (∑ j ∈ v, z.2 j) = z.1 + (∑ j ∈ v.erase i, z.2 j) + z.2 i
        rw [add_assoc, Finset.sum_erase_add _ _ hv]
      rw [he, he, hi] at h₀
      exact add_left_cancel h₀
    · have he (z : CubeSpace (𝓞 K) m) :
          vertex (𝓞 K) (adjacent v i) z = vertex (𝓞 K) v z + z.2 i := by
        rw [adjacent, ite_eq_right hv]
        change z.1 + (∑ j ∈ insert i v, z.2 j) = z.1 + (∑ j ∈ v, z.2 j) + z.2 i
        rw [Finset.sum_insert hv]
        abel
      rw [he, he, h₀] at hi
      exact add_left_cancel hi
  change x.1 + (∑ i ∈ v, x.2 i) = y.1 + (∑ i ∈ v, y.2 i) at h₀
  rw [ht] at h₀
  exact Prod.ext (add_right_cancel h₀) ht

private def points (B : Finset (𝓞 K)) (m : ℕ) :=
  (cubesIn B m).image (parameters K B)

private def lost {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) (t : G) : Finset G :=
  S.filter fun x => x - t ∉ S

private theorem lost_count (B : Finset (𝓞 K)) (t : CubeSpace (𝓞 K) m) :
    (lost (points B m) t).card ≤
      ∑ v : Finset (Fin m), (lost B (vertex (𝓞 K) v t)).card * B.card ^ m := by
  let Y (v : Finset (Fin m)) := (points B m).filter
    (fun x => vertex (𝓞 K) v (x - t) ∉ B)
  have hs : lost (points B m) t ⊆ Finset.univ.biUnion Y := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,hv⟩ := not_forall.mp (fun h => hx₂ ((parameter_image K B _).mpr h))
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx₁,hv⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun v _ => ?_
  let L := lost B (vertex (𝓞 K) v t)
  have hv (x : Y v) (u : Finset (Fin m)) : vertex (𝓞 K) u x.val ∈ B :=
    (parameter_image K B _).mp (Finset.mem_filter.mp x.property).1 u
  have hL (x : Y v) : vertex (𝓞 K) v x.val ∈ L := by
    refine Finset.mem_filter.mpr ⟨hv x v, ?_⟩
    rw [← map_sub]
    exact (Finset.mem_filter.mp x.property).2
  let f : Y v → L × (Fin m → B) := fun x =>
    (⟨_,hL x⟩, fun i => ⟨_,hv x (adjacent v i)⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply around_inj v
    exact congrArg (fun z : L × (Fin m → B) =>
      ((z.1 : 𝓞 K), fun i => (z.2 i : 𝓞 K))) hxy
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, L]
    using Fintype.card_le_of_injective f hf

private theorem lost_sum {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) (t : G)
    (a : G → ℝ) (ha : ∀ n, |a n| ≤ 1) :
    |(∑ n ∈ S, a (n+t)) - ∑ n ∈ S, a n| ≤ 2 * ((lost S t).card : ℝ) := by
  let T := S.image (fun n => n+t)
  have hinj : Function.Injective (fun n : G => n+t) := fun _ _ h => add_right_cancel h
  have he : ∑ n ∈ T, a n = ∑ n ∈ S, a (n+t) := Finset.sum_image hinj.injOn
  have hc : T.card = S.card := Finset.card_image_of_injective S hinj
  have hc' : (T \ S).card = (S \ T).card := by
    have h₁ := Finset.card_sdiff_add_card_inter T S
    have h₂ := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm T S] at h₁
    omega
  have he' : lost S t = S \ T := by
    ext x
    have hi : x ∈ T ↔ x - t ∈ S := by
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        simpa using hy
      · exact fun hx => Finset.mem_image.mpr ⟨_,hx,sub_add_cancel _ _⟩
    rw [lost, Finset.mem_filter, Finset.mem_sdiff, hi]
  have hb (F : Finset G) : |∑ n ∈ F, a n| ≤ (F.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := F) (fun n _ => ha n)
  rw [← he, ← Finset.sum_sdiff_sub_sum_sdiff, he']
  refine (abs_sub _ _).trans ((add_le_add (hb (T \ S)) (hb (S \ T))).trans ?_)
  rw [hc', two_mul]

variable {B : ℝ → Finset (𝓞 K)}

private theorem lost_small (reg : RegularWindows B (fun R => ((B R).card : ℝ)))
    (i : 𝓞 K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ((lost (B R) i).card : ℝ) ≤ δ * (B R).card := by
  filter_upwards [reg.shift (-i) δ hδ] with R hR
  let f (x : 𝓞 K) : ℝ := if x ∉ B R then 1 else 0
  have h := hR f (by intro x; unfold f; split <;> norm_num)
  have hz : (∑ x ∈ B R, f x) = 0 :=
    Finset.sum_eq_zero fun x hx => ite_eq_right (not_not.mpr hx)
  rw [hz, sub_zero] at h
  unfold f at h
  rw [Finset.sum_boole, abs_of_nonneg (by positivity)] at h
  simpa only [lost, sub_eq_add_neg] using h

/-- A lower bound on the number of cubes relative to that of all
origin-neighbour tuples. -/
def CubeLower (B : ℝ → Finset (𝓞 K)) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop,
    ((B R).card : ℝ) ^ (m+1) ≤ C * (cubesIn (B R) m).card

theorem cube_parameters_regular (reg : RegularWindows B (fun R => ((B R).card : ℝ)))
    (lower : CubeLower B m) :
    RegularWindows (fun R => (cubesIn (B R) m).image (parameters K (B R)))
      (fun R => ((cubesIn (B R) m).card : ℝ)) where
  pos := by
    filter_upwards [reg.pos] with R hR
    exact_mod_cast Finset.card_pos.mpr (cubesIn_nonempty
      (Finset.card_pos.mp (by exact_mod_cast hR : 0 < (B R).card)) m)
  mass := by
    refine ⟨1, zero_lt_one, Eventually.of_forall fun R => ?_⟩
    rw [one_mul]
    exact_mod_cast Finset.card_image_le
  shift := by
    intro t δ hδ
    obtain ⟨C,hC,hc⟩ := lower
    let η := δ / (2 * 2^m * C)
    have hη : 0 < η := by unfold η; positivity
    have hh : ∀ᶠ R in atTop, ∀ v ∈ (Finset.univ : Finset (Finset (Fin m))),
        ((lost (B R) (vertex (𝓞 K) v t)).card : ℝ) ≤ η * (B R).card :=
      (eventually_all_finset _).mpr fun v _ => lost_small reg _ hη
    filter_upwards [hc,hh] with R hR h
    intro u hu
    have h₁ : ((lost (points (B R) m) t).card : ℝ) ≤
        ∑ v : Finset (Fin m), ((lost (B R) (vertex (𝓞 K) v t)).card : ℝ) *
          (B R).card ^ m := by exact_mod_cast lost_count (B R) t
    refine (lost_sum (points (B R) m) t u hu).trans ?_
    calc
      _ ≤ 2 * ∑ _v : Finset (Fin m), η * (B R).card * (B R).card ^ m := by
        refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (by norm_num)
        exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (h v hv) (by positivity)
      _ = 2 * 2^m * η * ((B R).card : ℝ) ^ (m+1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        ring
      _ ≤ 2 * 2^m * η * (C * (cubesIn (B R) m).card) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by unfold η; field_simp

section NumberField

variable [NumberField K]

local instance emptyRing (p : Small w) : Fintype (ModRing K p.val) :=
  @Fintype.ofFinite _ (modRing_finite K (small_prime p).pos)

private def cubeQuot (K : Type) [Field K] [NumberField K] (w m : ℕ) :
    CubeSpace (𝓞 K) m →+ Residues K w m where
  toFun := cubeResidues K w
  map_zero' := by ext <;> simp [cubeResidues]
  map_add' x y := by ext <;> simp [cubeResidues]

/-- Empty products give the reciprocal class count, in the ordinary limit. -/
theorem empty_class (reg : RegularWindows B (fun R => ((B R).card : ℝ)))
    (lower : CubeLower B m) (a : Residues K w m) :
    Tendsto (fun R => primeClassMoment K (B R) ∅ a) atTop
      (𝓝 (1 / (Fintype.card (Residues K w m) : ℝ))) := by
  let g (u : Residues K w m) : ℝ := if u = a then 1 else 0
  let r := 1 / (Fintype.card (Residues K w m) : ℝ)
  have hg (u) : |g u| ≤ 1 := by unfold g; split <;> norm_num
  have hr : (𝔼 u, g u) = r := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [g,r]
  have hrw := cube_parameters_regular reg lower
  have hq : Function.Surjective (cubeQuot K w m) := fun u => simultaneous_lift K u
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hrw.pos, hrw.uniform_quotient _ hq zero_lt_one (half_pos hε)] with R hR h
  have hb := h g hg
  rw [Finset.sum_image (parameters_inj K (B R)).injOn, hr, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at hb
  rw [Real.dist_eq, primeClassMoment]
  simp only [Finset.prod_empty]
  change |(∑ x ∈ cubesIn (B R) m,
    g (cubeQuot K w m (parameters K (B R) x))) / (cubesIn (B R) m).card - r| < ε
  rw [div_sub' hR.ne', abs_div, abs_of_pos hR, div_lt_iff₀ hR]
  exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hR)

private theorem tail_empty (K : Type) [Field K] [NumberField K] (m w : ℕ) :
    eulerTail K (∅ : Finset (Finset (Fin m))) w = 1 := by
  have h (p : ℕ) : primeFactor K (∅ : Finset (Finset (Fin m))) p = 1 := by
    rw [primeFactor]
    split
    · simp only [beta, Finset.prod_empty, Fintype.expect_const]
    · rfl
  simp [eulerTail, h]

/-- No estimate for the empty product occurs in this analytic input. -/
def KaiNonemptyInput (K : Type) [Field K] [NumberField K]
    (B : ℝ → Finset (𝓞 K)) (m : ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (Finset (Fin m)), S.Nonempty →
    ∀ b : CubeSpace (𝓞 K) m,
    Tendsto (fun P => latticeMoment K (B P) w S b) atTop
      (𝓝 ((NumberField.dedekindZeta_residue K)⁻¹ ^ S.card *
        (∏' p, latticeFactor K w S b p) /
        (classModulus w : ℝ) ^ (Module.finrank ℚ K * (m+1))))

theorem classes_of_nonempty (reg : RegularWindows B (fun R => ((B R).card : ℝ)))
    (lower : CubeLower B m) (h : KaiNonemptyInput K B m) : KaiClassInput K B m := by
  intro w hw S a
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa only [Finset.card_empty, pow_zero, factor, Finset.prod_empty,
      Finset.prod_const_one, tail_empty, one_mul] using empty_class reg lower a
  obtain ⟨b, rfl⟩ := simultaneous_lift K a
  have ht := h w hw S hs b
  rw [latticeFactor_product, ← mul_assoc] at ht
  simp only [primeClassMoment_eq_lattice, card_residues, Nat.cast_pow]
  exact ht

theorem prime_boxes_of_nonempty (hm : 2 ≤ m)
    (reg : RegularWindows B (fun R => ((B R).card : ℝ))) (lower : CubeLower B m)
    (h : KaiNonemptyInput K B m) :
    Tendsto (fun w => limsup (fun P => boxUniformity (B P) m
      (fun x => principalMangoldt x - primeModel K w x)) atTop) atTop (𝓝 0) :=
  prime_boxes_of_classes K B m hm (classes_of_nonempty reg lower h)

private def unitBox (D : ℕ) : Set (Fin D → ℝ) := closedBall (fun _ => 1/2) (1/2)

private theorem unitBox_null (D : ℕ) : volume (frontier (unitBox D)) = 0 := by
  let z : Fin D → ℝ := fun _ => 1/2
  let r : ℝ := 1/2
  have hr : 0 < r := by unfold r; norm_num
  have hs : frontier (closedBall z r) ⊆ closedBall z r \ ball z r := by
    rw [frontier, isClosed_closedBall.closure_eq]
    exact fun _ hx => ⟨hx.1, fun hb => hx.2 (interior_maximal ball_subset_closedBall isOpen_ball hb)⟩
  have hfin : volume (ball z r) ≠ ⊤ := by
    rw [Real.volume_pi_ball _ hr]
    exact ENNReal.ofReal_ne_top
  refine measure_mono_null hs ?_
  rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet hfin,
    Real.volume_pi_closedBall _ hr.le, Real.volume_pi_ball _ hr, tsub_self]

private theorem cube_eq_unitBox (e : Coordinates K) (h : ℕ) (hh : 0 < h) :
    cube e (h+1) = region e (unitBox (Module.finrank ℚ K)) h := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  ext x
  rw [mem_cube_coords, unitBox, mem_region _ _ isBounded_closedBall hp, mem_closedBall,
    dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  refine forall_congr' fun i => ?_
  change 0 ≤ e x i ∧ e x i < ((h+1 : ℕ) : ℤ) ↔ ‖(e x i : ℝ) / h - 1/2‖ ≤ 1/2
  rw [Real.norm_eq_abs, abs_le, Nat.cast_add, Nat.cast_one]
  have hcast : (0 ≤ e x i ∧ e x i ≤ (h : ℤ)) ↔
      (0 : ℝ) ≤ e x i ∧ (e x i : ℝ) ≤ h := by norm_cast
  have hdiv : ((0 : ℝ) ≤ e x i ∧ (e x i : ℝ) ≤ h) ↔
      (0 : ℝ) ≤ (e x i : ℝ) / h ∧ (e x i : ℝ) / h ≤ 1 := by
    rw [le_div_iff₀ hp, div_le_iff₀ hp, zero_mul, one_mul]
  rw [show e x i < (h : ℤ) + 1 ↔ e x i ≤ (h : ℤ) by omega, hcast, hdiv]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem growing_cube_regular (e : Coordinates K) {h : ℝ → ℕ} (hh : Tendsto h atTop atTop) :
    RegularWindows (fun R => cube e (h R + 1))
      (fun R => ((cube e (h R + 1)).card : ℝ)) where
  pos := Eventually.of_forall fun R => by rw [card_cube]; positivity
  mass := ⟨1, zero_lt_one, Eventually.of_forall fun _ => by rw [one_mul]⟩
  shift := by
    intro i δ hδ
    have ht : Tendsto (fun R => (h R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hh
    have hs := region_shift e (unitBox _) isBounded_closedBall (unitBox_null _) i δ hδ
    filter_upwards [hh.eventually (eventually_gt_atTop 0), ht.eventually hs] with R hp hR
    intro u hu
    rw [card_cube, Nat.cast_pow, cube_eq_unitBox e (h R) hp]
    exact (hR u hu).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _) hδ.le)

/-- For integral boxes of side h+1 the only input consists of counts
involving at least one prime weight. -/
theorem prime_cubes_of_nonempty (e : Coordinates K) {h : ℝ → ℕ} (hh : Tendsto h atTop atTop)
    (hm : 2 ≤ m) (hprime : KaiNonemptyInput K (fun R => cube e (h R + 1)) m) :
    Tendsto (fun w => limsup (fun P => boxUniformity (cube e (h P + 1)) m
      (fun x => principalMangoldt x - primeModel K w x)) atTop) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := cubeCount_lower e m
  have ht : Tendsto (fun R => h R + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hh
  exact prime_boxes_of_nonempty hm (growing_cube_regular e hh)
    ⟨C,hC,ht.eventually hc⟩ hprime

end NumberField

def translateWindow (B : ℝ → Finset (𝓞 K)) (a : ℝ → 𝓞 K) (R : ℝ) :=
  (B R).image (fun x => x + a R)

private theorem card_translateWindow (a : ℝ → 𝓞 K) (R : ℝ) :
    (translateWindow B a R).card = (B R).card :=
  Finset.card_image_of_injective _ fun _ _ h => add_right_cancel h

private theorem translate_regular (reg : RegularWindows B (fun R => ((B R).card : ℝ)))
    (a : ℝ → 𝓞 K) :
    RegularWindows (translateWindow B a) (fun R => ((translateWindow B a R).card : ℝ)) where
  pos := by simpa only [card_translateWindow] using reg.pos
  mass := ⟨1, zero_lt_one, Eventually.of_forall fun _ => by rw [one_mul]⟩
  shift := by
    intro i δ hδ
    filter_upwards [reg.shift i δ hδ] with R hR
    intro u hu
    have hi : Function.Injective (fun x => x + a R) := fun _ _ h => add_right_cancel h
    rw [card_translateWindow, translateWindow, Finset.sum_image hi.injOn, Finset.sum_image hi.injOn]
    simpa only [add_right_comm _ i (a R)] using hR (fun x => u (x + a R)) (fun x => hu _)

private theorem translate_lower (lower : CubeLower B m) (a : ℝ → 𝓞 K) :
    CubeLower (translateWindow B a) m := by
  obtain ⟨C,hC,hb⟩ := lower
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with R hR
  rw [card_translateWindow]
  refine hR.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hi : Function.Injective (fun y : CubeSpace (𝓞 K) m => y + (a R,0)) :=
    fun _ _ h => add_right_cancel h
  have hs : (points (B R) m).image (fun y => y + (a R,0)) ⊆
      points (translateWindow B a R) m := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    refine (parameter_image K _ _).mpr fun v => ?_
    have he : vertex (𝓞 K) v (a R,0) = a R := by
      change a R + (∑ _i ∈ v, (0 : 𝓞 K)) = a R
      simp
    rw [map_add, he]
    exact Finset.mem_image.mpr ⟨_, (parameter_image K _ _).mp hx v, rfl⟩
  have hc := Finset.card_le_card hs
  unfold points at hc
  rw [Finset.card_image_of_injective _ hi,
    Finset.card_image_of_injective _ (parameters_inj K _),
    Finset.card_image_of_injective _ (parameters_inj K _)] at hc
  exact_mod_cast hc

variable [NumberField K]

/-- Arbitrary translates may vary with the scale. For example the centered
box of integral radius H is obtained by setting h = 2H and translating
by the vector with every coordinate equal to −H. -/
theorem prime_translated_cubes_of_nonempty (e : Coordinates K) {h : ℝ → ℕ}
    (hh : Tendsto h atTop atTop) (a : ℝ → 𝓞 K) (hm : 2 ≤ m)
    (hprime : KaiNonemptyInput K (translateWindow (fun R => cube e (h R + 1)) a) m) :
    Tendsto (fun w => limsup (fun P => boxUniformity
      (translateWindow (fun R => cube e (h R + 1)) a P) m
      (fun x => principalMangoldt x - primeModel K w x)) atTop) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := cubeCount_lower e m
  have ht : Tendsto (fun R => h R + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hh
  exact prime_boxes_of_nonempty hm (translate_regular (growing_cube_regular e hh) a)
    (translate_lower ⟨C,hC,ht.eventually hc⟩ a) hprime

end SarnakK.PrimeClasses
