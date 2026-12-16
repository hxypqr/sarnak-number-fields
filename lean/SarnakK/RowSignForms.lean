module

public import SarnakK.RowSignDensities
public import SarnakK.RowSignProduct

/-!
# Coefficient bounds and kernel indices for both affine systems
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem vertex_height (e : Coordinates K) (v : Finset (Fin m))
    (x : CubeSpace (𝓞 K) m) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ a, |realParameters e x a| ≤ r) (i : Fin dK) :
    |(e (vertex (𝓞 K) v x) i:ℝ)| ≤ ((m:ℝ)+1)*r := by
  have hc : (v.card:ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ v).trans_eq (Fintype.card_fin _)
  change |(e (x.1 + ∑ j ∈ v, x.2 j) i:ℝ)| ≤ _
  rw [map_add,Pi.add_apply,map_sum,Finset.sum_apply,Int.cast_add,Int.cast_sum,add_comm (m:ℝ),
    add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add (hx (i,none)) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun j _ => hx (i,some j))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hr

private theorem origin_height (e : Coordinates K) (v : Finset (Fin m))
    (b : CubeSpace (𝓞 K) m) {N : ℕ} (hN : 0 < N)
    (hb : ‖realParameters e b‖ ≤ (N:ℝ)) (i : Fin dK) :
    |(e (vertex (𝓞 K) v b) i:ℝ)| / N ≤ (m:ℝ)+1 := by
  rw [div_le_iff₀ (by positivity)]
  exact vertex_height e v b (Nat.cast_nonneg _) (fun a => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans hb) i

private theorem slope_height (e : Coordinates K) (v : Finset (Fin m))
    (x : CubeSpace (𝓞 K) m) (q : ℕ)
    (hx : ∀ a, |realParameters e x a| ≤ 1) (i : Fin dK) :
    |(e ((q:𝓞 K)*vertex (𝓞 K) v x) i:ℝ)| ≤ (q:ℝ)*((m:ℝ)+1) := by
  have ht := vertex_height e v x zero_le_one hx i
  rw [mul_one] at ht
  rw [← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

private theorem single_bound {I : Type} [DecidableEq I] (i j : I) :
    |((Pi.single i 1 : I → ℤ) j:ℝ)| ≤ 1 := by
  by_cases h : j = i <;> simp [h]

theorem cube_height (e : Coordinates K) (v : Finset (Fin m))
    (b : CubeSpace (𝓞 K) m) {q N : ℕ} {H : ℝ} (hN : 0 < N)
    (hb : ‖realParameters e b‖ ≤ (N:ℝ)) (hq : 0 < q)
    (hH : (q:ℝ)*((m:ℝ)+1) ≤ H) :
    FormHeight e (cubeCoordinates e m) N H (vertex (𝓞 K) v b)
      ((q:𝓞 K) • vertex (𝓞 K) v) := by
  refine ⟨fun i => (origin_height e v b hN hb i).trans
    ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq : 1 ≤ (q:ℝ))).trans hH),?_⟩
  let _ : DecidableEq (Axis dK m) := Classical.typeDecidableEq _
  intro i j
  refine (slope_height e v _ q ?_ j).trans hH
  intro a
  change |(cubeCoordinates e m ((cubeCoordinates e m).symm (Pi.single i 1)) a:ℝ)| ≤ 1
  rw [AddEquiv.apply_symm_apply]
  exact single_bound i a

theorem pair_height (e : Coordinates K) (v : Finset (Fin m))
    (b : CubeSpace (𝓞 K) m) {q N : ℕ} {H : ℝ} (hN : 0 < N)
    (hb : ‖realParameters e b‖ ≤ (N:ℝ)) (hq : 0 < q)
    (hH : (q:ℝ)*((m:ℝ)+1) ≤ H) (j : Bool) :
    FormHeight e (pairCoordinates (cubeCoordinates e m)) N H (vertex (𝓞 K) v b)
      ((q:𝓞 K) • pairForm (K := K) (vertex (𝓞 K) v) j) := by
  refine ⟨(cube_height e v b hN hb hq hH).1,?_⟩
  intro i k
  let _ : DecidableEq (Axis dK m ⊕ Axis dK m) := Classical.typeDecidableEq _
  let f := pairCoordinates (cubeCoordinates e m)
  let z := f.symm (Pi.single i 1)
  have hz (a) : |(f z a:ℝ)| ≤ 1 := by
    unfold z
    rw [AddEquiv.apply_symm_apply]
    exact single_bound _ _
  cases j
  · exact (slope_height e v z.2 q (fun a => hz (.inr a)) k).trans hH
  exact (slope_height e v z.1 q (fun a => hz (.inl a)) k).trans hH

theorem pair_kernel (w : ℕ) (v : Finset (Fin m)) (h : PairIndex K w v)
    (j k : Bool) (hjk : j ≠ k) :
    Finite (𝓞 K ⧸ kernelImage (classModulus w : 𝓞 K)
      (pairForm (K := K) (vertex (𝓞 K) v) j) (pairForm (K := K) (vertex (𝓞 K) v) k)) := by
  cases j <;> cases k
  · exact (hjk rfl).elim
  · exact h.2.2.1
  · exact h.1.2.1
  exact (hjk rfl).elim

end SarnakK.PrimeClasses
