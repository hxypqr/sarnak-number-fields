module

public import SarnakK.PhaseBlock

/-!
# The diagonal and off-diagonal costs of a packet of modulation frequencies
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

variable {Ω I J V B : Type} [MeasurableSpace Ω] [Fintype I] [Fintype B]
    {μ : Measure Ω} {A : Finset V} {E : Finset ((↥A × J) × (↥A × J))}
    {Y N C W e : ℝ}

variable {D : EdgeData μ I E Y N C W e} {a : B → ↥A → ℂ} {g : B → I → ℂ} {ε : ℝ}


theorem kernel_sum {z : Ω → ↥A → ℂ} {ρ b w : Ω → ℝ} {δ : ℝ}
    (hz : ∀ x, Measurable (fun ξ => z ξ x)) (hu : ∀ ξ x, ‖z ξ x‖ = 1)
    (hδ : 0 ≤ δ) (hr : Integrable ρ μ) (hb : Integrable b μ) (hw : Integrable w μ)
    (hp : ∀ ξ, 0 ≤ ρ ξ) (hmain : ∀ ξ, 0 ≤ b ξ) (hwpos : ∀ ξ, 0 ≤ w ξ)
    (hle : ∀ ξ, ρ ξ ≤ b ξ + δ * w ξ) (hC : (∫ ξ, b ξ ∂μ) ≤ C)
    (hW : (∫ ξ, w ξ ∂μ) ≤ W)
    (ho : ∀ x y, x ≠ y → kernel μ (phase z) w x y = 0)
    (S : Finset ↥A) :
    (∑ x ∈ S, ∑ y ∈ S, kernel μ (phase z) ρ x y) ≤ C*(S.card:ℝ)^2 + δ*W*S.card := by
  obtain ⟨F,hF,hf⟩ := character_comparison z hz hu zero_le_one hδ hr hb hw hp
    hmain hwpos hle hC hW ho (kernel μ (phase z) ρ) (fun _ _ => le_rfl)
  let f : ↥A → ℝ := fun x => if x ∈ S then 1 else 0
  have he (v : ↥A → ℝ) : (∑ x, f x * v x) = ∑ x ∈ S, v x := by
    simp only [f,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hf' : (∑ x, f x ^ 2) = (S.card:ℝ) := by
    simp_rw [sq,he f]
    simp [f]
  have hstep (x : ↥A) : RobustSet.step 1 F f x = ∑ y ∈ S, F x y := by
    simp only [RobustSet.step,one_mul]
    simpa only [mul_comm] using he (F x)
  have h := (le_abs_self _).trans (hf f)
  simp only [one_mul,he,hstep,hf'] at h
  refine (Finset.sum_le_sum (s:=S) fun x _ => Finset.sum_le_sum (s:=S)
    fun y _ => hF x y).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith only [h]

omit [MeasurableSpace Ω] [Fintype B] in
theorem packet_diagonal {T : Type} (z : Ω → T → ℂ) (u : B → T → ℂ)
    (hu : ∀ i x, ‖u i x‖ = 1) (i : B) : modulated z u (i,i) = z := by
  funext ξ x
  simp only [modulated,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,
    Complex.ofReal_one,mul_one]

set_option maxHeartbeats 850000 in
omit [Fintype B] in
theorem PacketInput.kernel_bound (T : PacketInput D a g ε) (he : 2*e^2 ≤ ε^2)
    (k : B × B) (S : Finset ↥A) :
    (∑ x ∈ S, ∑ y ∈ S, packetKernel D a g k x y) ≤
      (if k.1 = k.2 then C else 0)*(S.card:ℝ)^2 + ε^2*W*S.card := by
  rcases k with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp only [packetKernel,packet_diagonal D.z a T.unit,packet_diagonal D.χ g T.label,ite_true]
    refine kernel_sum D.meas D.unit (sq_nonneg _) D.densityInt D.mainInt D.smoothInt
      (fun ξ => mul_nonneg (D.nonneg ξ) (sq_nonneg _))
      (fun ξ => mul_nonneg (mul_nonneg (by norm_num) (D.nonneg ξ)) (sq_nonneg _))
      (fun ξ => (D.nonneg ξ).trans (D.upper ξ)) ?_ D.totalMain D.totalSmooth D.separated S
    intro ξ
    exact (prime_density_bound _ _ _ D.nonneg D.prime ξ).trans
      (add_le_add le_rfl (mul_le_mul he (D.upper ξ) (D.nonneg ξ) (sq_nonneg _)))
  simp only [h,ite_false,packetKernel]
  have hmeas (x : ↥A) : Measurable (fun ξ => modulated D.z a (i,j) ξ x) :=
    (D.meas x).mul measurable_const
  have hu (ξ x) : ‖modulated D.z a (i,j) ξ x‖ = 1 := by
    simp [modulated,D.unit,T.unit]
  refine kernel_sum hmeas hu (sq_nonneg _) (T.densityInt _) (integrable_zero _ _ _) D.smoothInt
    (fun ξ => mul_nonneg (D.nonneg ξ) (sq_nonneg _)) (fun _ => le_rfl)
    (fun ξ => (D.nonneg ξ).trans (D.upper ξ)) ?_ (by simp) D.totalSmooth (T.separated _) S
  intro ξ
  simp only [primeDensity,Pi.zero_apply,zero_add]
  rw [mul_comm (ε^2)]
  exact mul_le_mul (D.upper ξ) (pow_le_pow_left₀ (norm_nonneg _) (T.prime (i,j) h ξ) 2)
    (sq_nonneg _) ((D.nonneg ξ).trans (D.upper ξ))

end SarnakK.Frequency
