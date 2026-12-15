module

public import SarnakK.ShortTransfer
public import SarnakK.Packing

/-!
# Discarding the thin parts of a dilated lattice region

At a single embedding, translating a thin slice by integers spaced more
than twice its width gives disjoint copies. An additional common shift
puts all copies inside one fixed archimedean annulus. Its counting bound
is independent of the number of copies.
-/

@[expose] public section
namespace SarnakK

open Filter NumberField
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma slice_shifts (N : ℕ) {B L R : ℝ} (hB : 0 < B)
    (hL : 4 * (N : ℝ) < L) (hR : 1 < R) (hbig : 2 * (N : ℝ) < R) :
    ∃ t : Fin N → ℕ,
      (∀ i, (B + 1) * R < (t i : ℝ) ∧ (t i : ℝ) ≤ (B + 3) * R) ∧
      ∀ i j, i < j → (t i : ℝ) + 2 * (R / L) < t j := by
  have hp : 0 < R := zero_lt_one.trans hR
  have hl : 0 < L := lt_of_le_of_lt (by positivity) hL
  let a := ⌊(B + 1) * R⌋₊ + 1
  let m := ⌊2 * (R / L)⌋₊ + 1
  have ha : (B + 1) * R < (a : ℝ) := by simpa [a] using Nat.lt_floor_add_one ((B + 1) * R)
  have ha' : (a : ℝ) ≤ (B + 1) * R + 1 := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hm : 2 * (R / L) < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one (2 * (R / L))
  have hm' : (m : ℝ) ≤ 2 * (R / L) + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hNm : (N : ℝ) * m ≤ R := by
    have hb : 4 * (N : ℝ) * (R / L) ≤ R :=
      (mul_le_mul_of_nonneg_right hL.le (by positivity : 0 ≤ R / L)).trans_eq
        (mul_div_cancel₀ _ hl.ne')
    refine (mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ N)).trans ?_
    linarith only [hb, hbig]
  let t (i : Fin N) := a + i.val * m
  refine ⟨t, fun i => ?_, fun i j hij => ?_⟩
  · simp only [t, Nat.cast_add, Nat.cast_mul]
    have hi : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    constructor
    · exact ha.trans_le (le_add_of_nonneg_right (by positivity))
    · linarith only [ha', hR, (mul_le_mul_of_nonneg_right hi
        (by positivity : 0 ≤ (m : ℝ))).trans hNm]
  · have hij' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    simp only [t, Nat.cast_add, Nat.cast_mul]
    linarith only [hm, mul_le_mul_of_nonneg_right hij' (by positivity : 0 ≤ (m : ℝ))]

private lemma slice_card {B L R : ℝ} (hB : 0 < B) (hp : 0 < R) (N : ℕ)
    (t : Fin N → ℕ) (ht : ∀ i, (B + 1) * R < (t i : ℝ) ∧ (t i : ℝ) ≤ (B + 3) * R)
    (hgap : ∀ i j, i < j → (t i : ℝ) + 2 * (R / L) < t j)
    (φ : K →+* ℂ) (S : Finset (𝓞 K))
    (hs : ∀ x ∈ S, ‖φ (x : K)‖ < R / L)
    (hb : ∀ x ∈ S, ∀ ψ : K →+* ℂ, ‖ψ (x : K)‖ ≤ B * R) :
    S.card * N ≤ (annulus K (2 * B + 3) R).card := by
  have hcast (ψ : K →+* ℂ) (x : 𝓞 K) (i : Fin N) :
      ψ ((x + (t i : 𝓞 K) : 𝓞 K) : K) = ψ (x : K) + (t i : ℂ) := by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_natCast]
  have hmem (x : S) (i : Fin N) : x.val + (t i : 𝓞 K) ∈ annulus K (2 * B + 3) R := by
    apply mem_annulus.mpr
    intro ψ
    rw [hcast]
    have hx := hb x.val x.property ψ
    constructor
    · refine (div_le_self hp.le (by linarith : 1 ≤ 2 * B + 3)).trans ?_
      have h := norm_sub_le (ψ (x.val : K) + (t i : ℂ)) (ψ (x.val : K))
      rw [add_sub_cancel_left, Complex.norm_natCast] at h
      linarith only [h, hx, (ht i).1]
    · refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast]
      linarith only [hx, (ht i).2]
  let f : S × Fin N → ↥(annulus K (2 * B + 3) R) :=
    fun p => ⟨p.1.val + (t p.2 : 𝓞 K), hmem p.1 p.2⟩
  have hf : Function.Injective f := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have he' : x.val + (t i : 𝓞 K) = y.val + (t j : 𝓞 K) := congrArg Subtype.val he
    have hij : i = j := by
      have h := congrArg (fun z : 𝓞 K => φ (z : K)) he'
      dsimp only at h
      rw [hcast, hcast] at h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re] at h'
      have hx := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hs x.val x.property))
      have hy := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hs y.val y.property))
      rcases lt_trichotomy i j with hij | hij | hij
      · linarith only [h', hx.2, hy.1, hgap i j hij]
      · exact hij
      · linarith only [h', hx.1, hy.2, hgap j i hij]
    subst j
    exact Prod.ext (Subtype.ext (add_right_cancel he')) rfl
  simpa using Fintype.card_le_of_injective f hf

/-- Boundedness suffices, even for a region with irregular boundary. -/
theorem annulus_tail (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (hΩ : Bornology.IsBounded Ω) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
      (((region e Ω R) \ (annulus K L R)).card : ℝ) ≤ ε * R ^ Module.finrank ℚ K := by
  obtain ⟨B, hB, hb⟩ := region_embeddings e Ω hΩ
  obtain ⟨C, hC, hc⟩ := annulus_card_bound e (2 * B + 3) (by linarith)
  let F := (Finset.univ : Finset (K →+* ℂ))
  obtain ⟨N, hN⟩ := exists_nat_gt ((F.card : ℝ) * C / ε)
  have hn : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hcoef := ((div_lt_iff₀ hε).mp hN).le
  filter_upwards [eventually_gt_atTop (4 * (N : ℝ)), eventually_ge_atTop B] with L hL hL'
  filter_upwards [hb, hc, eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (2 * (N : ℝ))]
    with R houter hcount hR hbig
  have hp := zero_lt_one.trans hR
  obtain ⟨t, ht, hgap⟩ := slice_shifts N hB hL hR hbig
  let A := region e Ω R
  let S (φ : K →+* ℂ) := A.filter fun x => ‖φ (x : K)‖ < R / L
  have hsub : A \ annulus K L R ⊆ F.biUnion S := by
    intro x hx
    obtain ⟨hx', hout⟩ := Finset.mem_sdiff.mp hx
    by_contra h
    apply hout
    apply mem_annulus.mpr
    intro φ
    refine ⟨le_of_not_gt (fun hl => h ?_), (houter x hx' φ).trans
      (mul_le_mul_of_nonneg_right hL' hp.le)⟩
    exact Finset.mem_biUnion.mpr ⟨φ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx', hl⟩⟩
  have hcard : (A \ annulus K L R).card ≤ ∑ φ ∈ F, (S φ).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  let V := R ^ Module.finrank ℚ K
  have hv : 0 < V := pow_pos hp _
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ (∑ φ ∈ F, ((S φ).card : ℝ)) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hn.le
    _ = ∑ φ ∈ F, ((S φ).card : ℝ) * N := Finset.sum_mul _ _ _
    _ ≤ ∑ _φ ∈ F, C * V := by
      refine Finset.sum_le_sum fun φ _ => ?_
      have h := slice_card hB hp N t ht hgap φ (S φ)
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx => houter x (Finset.mem_filter.mp hx).1)
      exact le_trans (by exact_mod_cast h) hcount
    _ = (F.card : ℝ) * C * V := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (N : ℝ) * ε * V := mul_le_mul_of_nonneg_right hcoef hv.le
    _ = ε * V * N := by ring

end SarnakK
