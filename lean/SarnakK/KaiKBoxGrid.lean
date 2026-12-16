module

public import SarnakK.RaisingBridgeEnlarge

/-!
# Real polynomial growth from an integer product grid
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField Filter MvPolynomial Horizontal

/-- Values at the integer grid 0,…,s control the entire cube of radius T
at the optimal power T^s. The constant depends only on dimension and degree. -/
theorem grid_growth (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ s →
      ∀ B T : ℝ, 0 ≤ B → 1 ≤ T →
      (∀ v : ι → Fin (s+1), |eval (fun j => ((v j).val:ℝ)) P| ≤ B) →
      ∀ x : ι → ℝ, ‖x‖ ≤ T → |eval x P| ≤ A*B*T^s := by
  let Ω := ι → Fin (s+1)
  let v (a : Ω) (i : ι) := ((a i).val:ℝ)
  let W := restrictTotalDegree ι ℝ s
  let L : W →ₗ[ℝ] (Ω → ℝ) := {
    toFun := fun p a => eval (v a) p.val
    map_add' := by intro p q; funext a; exact map_add (eval (v a)) p.val q.val
    map_smul' := by
      intro r p
      funext a
      change eval (v a) (r • p.val) = r * eval (v a) p.val
      rw [smul_eq_C_mul,map_mul,eval_C] }
  have hi : LinearMap.ker L = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro p hp
    have hzero := LinearMap.mem_ker.mp hp
    apply Subtype.ext
    change p.val = 0
    let S := (Finset.range (s+1)).image fun n : ℕ => (n:ℝ)
    have hs : s < S.card := by
      simp [S,Finset.card_image_of_injective _ (Nat.cast_injective (R := ℝ))]
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
    · have hd := (mem_restrictTotalDegree ι s p.val).mp p.property
      exact fun i => (degreeOf_le_totalDegree _ i).trans_lt (hd.trans_lt hs)
    intro x hx
    choose n hn he using fun i => Finset.mem_image.mp (hx i)
    let a : Ω := fun i => ⟨n i, Finset.mem_range.mp (hn i)⟩
    have hxa : v a = x := funext he
    rw [← hxa]
    exact congrFun hzero a
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective hi
  let g := W.subtype.comp G
  let q (a : Ω) := g (Pi.single a 1)
  have hd (a : Ω) : (q a).totalDegree ≤ s :=
    (mem_restrictTotalDegree ι s _).mp (G (Pi.single a 1)).property
  choose C₀ hc h using fun a => eval_power_bound (q a) (hd a)
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun a _ => hc a)
  refine ⟨(∑ a, C₀ a)+1,by positivity,?_⟩
  intro P hP B T hB hT hb x hx
  let u : W := ⟨P,(mem_restrictTotalDegree ι s P).mpr hP⟩
  have hu : g (L u) = P := congrArg Subtype.val (LinearMap.congr_fun hG u)
  have hsum : L u = ∑ a, eval (v a) P • (Pi.single a 1 : Ω → ℝ) := by
    funext b
    rw [Finset.sum_apply]
    symm
    apply (Finset.sum_eq_single b ?_ ?_).trans
    · simp [L,u]
    · intro a _ hab
      simp [Pi.single_eq_of_ne (Ne.symm hab)]
    · simp
  rw [← hu, hsum, map_sum, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, C₀ a * B * T^s := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [map_smul, smul_eq_C_mul, map_mul, eval_C, abs_mul,
        show C₀ a * B * T^s = B * (C₀ a * T^s) by ring]
      exact mul_le_mul (hb a) (h a T hT x hx) (abs_nonneg _) hB
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have := zero_le_one.trans hT
      gcongr
      linarith

end SarnakK.PrimeTransfer.MarkGraph
