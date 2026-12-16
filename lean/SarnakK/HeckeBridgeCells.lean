module

public import SarnakK.CompactNet
public import SarnakK.HeckeBridgeMass
public import SarnakK.BallSupply

/-!
# A narrow cell with substantial reciprocal mass

Choose a fixed finite cover before seeing the scale or the test.
The centre may depend on the observed bias. The bound on the mass
uses only the count on the whole ball and the variance of the second
mark. No prime-counting theorem is applied to an arbitrary subset.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open Filter NumberField PrimeTransfer Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "V" => mixedEmbedding.mixedSpace K
local notation "Test" => (𝓞 K → ℂ)

def BallSupply.Cell (i : ℕ) (ξ c : ℝ) (P : Finset (𝓞 K)) : Prop :=
  P ⊆ A.T (2^i) ∧ P.Nonempty ∧ c / ((i : ℝ) + 1) ≤ realMass P ∧
    ∃ z ∈ Metric.ball (1 : V) A.r, ∀ p ∈ P,
      dist (((2^i : ℕ) : ℝ)⁻¹ • arch K p) z < ξ

theorem BallSupply.cell_cover_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 < ξ →
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ C*(1+ξ⁻¹)^Module.finrank ℝ V ∧
    ∃ g : V → V, ∀ n : ℕ,
      ((A.T n).image (fun p => g ((n : ℝ)⁻¹ • arch K p))).card ≤ N ∧
      ∀ p ∈ A.T n, g ((n : ℝ)⁻¹ • arch K p) ∈ Metric.ball (1 : V) A.r ∧
        dist ((n : ℝ)⁻¹ • arch K p) (g ((n : ℝ)⁻¹ • arch K p)) < ξ := by
  let B := Metric.ball (1 : V) A.r
  have hB : IsCompact (closure B) := Metric.isBounded_ball.isCompact_closure
  obtain ⟨C,hC,hnet⟩ := compact_net hB
  let d := Module.finrank ℝ V
  refine ⟨C*4^d + 1,by positivity,?_⟩
  intro ξ hξ
  let ε := (4*(1+ξ⁻¹))⁻¹
  have hh : 1 ≤ 1+ξ⁻¹ := le_add_of_nonneg_right (by positivity)
  have he : ε+ε < ξ := by
    unfold ε
    rw [← mul_two,inv_mul_lt_iff₀ (by positivity)]
    field_simp
    linarith
  obtain ⟨E,_,hE,hcov⟩ := hnet ε (by unfold ε; positivity)
    (inv_le_one_of_one_le₀ (by linarith))
  have names (x : V) : ∃ z, x ∈ B → z ∈ E ∧ dist x z ≤ ε := by
    by_cases hx : x ∈ B
    · obtain ⟨z,hz⟩ := hcov x (subset_closure hx)
      exact ⟨z,fun _ => hz⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose n hn using names
  have pick (z : V) : ∃ y, (∃ x ∈ B, dist x z ≤ ε) → y ∈ B ∧ dist y z ≤ ε := by
    by_cases hz : ∃ x ∈ B, dist x z ≤ ε
    · obtain ⟨y,hy⟩ := hz
      exact ⟨y,fun _ => hy⟩
    exact ⟨z,fun h => (hz h).elim⟩
  choose p hp using pick
  refine ⟨E.card+1,Nat.succ_pos _,?_,p ∘ n,fun m => ⟨?_,?_⟩⟩
  · unfold ε at hE
    rw [inv_inv,mul_pow,← mul_assoc] at hE
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add hE (one_le_pow₀ hh)
  · refine (Finset.card_le_card (t := E.image p) ?_).trans
      (Finset.card_image_le.trans (Nat.le_succ _))
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨_,(hn _ ((A.full m q).mp hq).2.2).1,rfl⟩
  intro q hq
  let x := (m : ℝ)⁻¹ • arch K q
  have hx : x ∈ B := ((A.full m q).mp hq).2.2
  have hd := (hn x hx).2
  have hy := hp (n x) ⟨x,hx,hd⟩
  exact ⟨hy.1,(dist_triangle_right _ _ (n x)).trans_lt
    ((add_le_add hd hy.2).trans_lt he)⟩

theorem BallSupply.cell_cover {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ N : ℕ, 0 < N ∧ ∃ g : V → V, ∀ n : ℕ,
      ((A.T n).image (fun p => g ((n : ℝ)⁻¹ • arch K p))).card ≤ N ∧
      ∀ p ∈ A.T n, g ((n : ℝ)⁻¹ • arch K p) ∈ Metric.ball (1 : V) A.r ∧
        dist ((n : ℝ)⁻¹ • arch K p) (g ((n : ℝ)⁻¹ • arch K p)) < ξ := by
  obtain ⟨C,_,h⟩ := A.cell_cover_bounded
  obtain ⟨N,hN,_,hg⟩ := h ξ hξ
  exact ⟨N,hN,hg⟩

theorem BallSupply.dyadic_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      (A.T (2 ^ i)).Nonempty ∧ c / ((i : ℝ) + 1) ≤ realMass (A.T (2 ^ i)) := by
  apply A.lower.dyadic_mass (by norm_num : (0 : ℝ) < 5/4)
  intro n p hp
  rw [normN,Complex.norm_natCast]
  exact ⟨(A.bounds n p hp).1,(A.bounds n p hp).2.2⟩

set_option maxHeartbeats 1200000 in
theorem BallSupply.select_cell_bounded :
    ∃ C : ℝ, 0 < C ∧
    ∃ N₀ : ℕ, ∀ ξ M u : ℝ, 0 < ξ → 0 < M → 0 < u →
    ∃ c : ℝ, 0 < c ∧
    c⁻¹ ≤ C*(1+ξ⁻¹)^Module.finrank ℝ V * (2*(M+1)*M)*u⁻¹ ∧ ∀ i : ℕ, N₀ ≤ i →
    ∀ (L X : ℝ), 0 < L → ∀ (Q : Finset (𝓞 K)), (∀ q ∈ Q, Prime (Ideal.span {q})) →
      (∀ p ∈ A.T (2^i), ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) →
      let S := annulus K (4 * L) (X / ((2^i : ℕ) : ℝ))
      harmonicMoment S (fun _ => 1) ≤ M ^ 2 →
      harmonicMoment S (fun n => orderedMass Q 1 n - 1) ≤ 1 →
      ∀ F : Test, (∀ n, ‖F n‖ ≤ 1) → (∀ n ∉ annulus K (2 * L) X, F n = 0) →
      2 * u ≤ totalPair (A.T (2^i)) Q 1 F →
        ∃ P, A.Cell i ξ c P ∧ u < totalPair P Q 1 F := by
  obtain ⟨a,ha,hcount⟩ := A.dyadic_lower
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hcount
  obtain ⟨C,hC,hcov⟩ := A.cell_cover_bounded
  refine ⟨C/a,by positivity,N₀,?_⟩
  intro ξ M u hξ hm hu
  obtain ⟨N,hN,hcard,g,hg⟩ := hcov ξ hξ
  let B := 2 * (M + 1) * M
  have hB : 0 < B := by unfold B; positivity
  refine ⟨u * a / ((N : ℝ) * B),by positivity,?_,?_⟩
  · rw [inv_div]
    calc
      _ ≤ C*(1+ξ⁻¹)^Module.finrank ℝ V * B / (u*a) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hB.le) (by positivity)
      _ = _ := by unfold B; ring
  intro i h₀
  have hi := hN₀ i h₀
  intro L X hL Q hq hd S hone herr F hF hout hbig
  let n := (2 : ℕ)^i
  let f (p : 𝓞 K) := g ((n : ℝ)⁻¹ • arch K p)
  have hp (p : 𝓞 K) (h : p ∈ A.T n) := (A.bounds n p h).1
  have hf : (Function.support F).Finite := by
    apply (annulus K (2 * L) X).finite_toSet.subset
    intro x hx
    by_contra h
    exact hx (hout x h)
  have hb (U : Finset (𝓞 K)) (hs : U ⊆ A.T n) (hne : U.Nonempty) :
      totalPair U Q 1 F ≤ B := by
    refine first_pair_bound U Q S F hne (fun p h => hp p (hs h)) hq
      (fun p h => hd p (hs h)) hf hF ?_ hm hone herr
    intro x hx
    refine lower_vanishes _ _ F hout x ?_
    intro p h hh
    exact hx (dyadic_mem_annulus_of_mul (show 0 < n by unfold n; positivity)
      hL (A.scaled n p (hs h)) hh)
  obtain ⟨z,hz,hne,hpair,hmass⟩ := substantial_fibre f (A.T n) Q _ F hi.1 hp hout hu hbig hb
  let P := (A.T n).filter (fun p => f p = z)
  have hsub : P ⊆ A.T n := Finset.filter_subset _ _
  have hmp := realMass_pos hne (fun p h => hp p (hsub h))
  refine ⟨P,⟨hsub,hne,?_,?_⟩,hpair⟩
  · have hle : (((A.T n).image f).card : ℝ) ≤ N := Nat.cast_le.mpr (hg n).1
    calc
      _ = u * (a / ((i : ℝ) + 1)) / ((N : ℝ) * B) := by ring
      _ ≤ realMass P := by
        rw [div_le_iff₀ (by positivity : 0 < (N : ℝ) * B)]
        refine ((mul_le_mul_of_nonneg_left hi.2 hu.le).trans hmass).trans ?_
        exact (mul_le_mul_of_nonneg_right hle (mul_nonneg hmp.le hB.le)).trans_eq (by ring)
  · have hz' : z ∈ Metric.ball (1 : V) A.r := by
      obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hz
      exact ((hg n).2 p hp').1
    refine ⟨z,hz',fun p h => ?_⟩
    obtain ⟨hmem,heq⟩ := Finset.mem_filter.mp h
    rw [← heq]
    exact ((hg n).2 p hmem).2

theorem BallSupply.select_cell_after :
    ∃ N₀ : ℕ, ∀ ξ M u : ℝ, 0 < ξ → 0 < M → 0 < u →
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, N₀ ≤ i →
    ∀ (L X : ℝ), 0 < L → ∀ (Q : Finset (𝓞 K)), (∀ q ∈ Q, Prime (Ideal.span {q})) →
      (∀ p ∈ A.T (2^i), ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) →
      let S := annulus K (4 * L) (X / ((2^i : ℕ) : ℝ))
      harmonicMoment S (fun _ => 1) ≤ M ^ 2 →
      harmonicMoment S (fun n => orderedMass Q 1 n - 1) ≤ 1 →
      ∀ F : Test, (∀ n, ‖F n‖ ≤ 1) → (∀ n ∉ annulus K (2 * L) X, F n = 0) →
      2 * u ≤ totalPair (A.T (2^i)) Q 1 F →
        ∃ P, A.Cell i ξ c P ∧ u < totalPair P Q 1 F := by
  obtain ⟨C,_,N,h⟩ := A.select_cell_bounded
  refine ⟨N,?_⟩
  intro ξ M u hξ hm hu
  obtain ⟨c,hc,_,hs⟩ := h ξ M u hξ hm hu
  exact ⟨c,hc,hs⟩

set_option maxHeartbeats 1200000 in
theorem BallSupply.select_cell {ξ M u : ℝ} (hξ : 0 < ξ) (hm : 0 < M) (hu : 0 < u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
    ∀ (L X : ℝ), 0 < L → ∀ (Q : Finset (𝓞 K)), (∀ q ∈ Q, Prime (Ideal.span {q})) →
      (∀ p ∈ A.T (2^i), ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) →
      let S := annulus K (4 * L) (X / ((2^i : ℕ) : ℝ))
      harmonicMoment S (fun _ => 1) ≤ M ^ 2 →
      harmonicMoment S (fun n => orderedMass Q 1 n - 1) ≤ 1 →
      ∀ F : Test, (∀ n, ‖F n‖ ≤ 1) → (∀ n ∉ annulus K (2 * L) X, F n = 0) →
      2 * u ≤ totalPair (A.T (2^i)) Q 1 F →
        ∃ P, A.Cell i ξ c P ∧ u < totalPair P Q 1 F := by
  obtain ⟨N,hN⟩ := A.select_cell_after
  obtain ⟨c,hc,h⟩ := hN ξ M u hξ hm hu
  exact ⟨c,hc,eventually_atTop.2 ⟨N,h⟩⟩

end SarnakK.Hecke
