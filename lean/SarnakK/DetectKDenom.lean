module

public import SarnakK.DetectKChart

/-!
# A common denominator in the original chart from a second-kind grid

Scale all generator parameters along a single integral direction.
The trajectory has degree at most s even when the number of generators
is large. Interpolation on the q-multiple progression therefore incurs
only the loss (q s!)^s.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Malcev.Terms OrdinaryLaw Lifting Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M n q Q : ℕ} (A : X.CentralData s M)

local notation "J" => Fin (Module.finrank ℚ K)

theorem flow_path (x : X.G) {f : 𝓞 K → ℝ} (hf : (monomials e 1).Spans f) :
    (fun t => A.flow x (f t)) ∈ X.paths := by
  rw [X.graded]
  intro i
  simp only [A.flow_coord,Interpolation.eval_range (A.power_degree x i)]
  apply Spans.sums
  intro j hj
  exact ((hf.nat_power j).raise (by simpa using (Nat.le_of_lt_succ
    (Finset.mem_range.mp hj)))).scalar _

theorem product_path (v : X.I → ℝ) (j : J) (hn : n ≤ Fintype.card X.I) :
    (fun t => A.partialProduct (fun i => v i * rawTime e t j) n) ∈ X.paths := by
  induction n with
  | zero => exact X.paths.one_mem
  | succ n ih =>
    simp only [A.product_step _ hn]
    exact X.paths.mul_mem (ih (by omega)) (A.flow_path _ ((rawTime_spans e j).scalar _))

theorem chart_denom (hg : X.ExactGrid) (hq : 0 < q) {v : X.I → ℝ} (hv : ∀ i, Denom q (v i))
    (i : X.I) : Denom (Interpolation.gridCost 1 q s) (X.coord (A.chart hg v) i) := by
  let j : J := ⟨0,Module.finrank_pos⟩
  let u (t : 𝓞 K) (i : X.I) := v i * rawTime e t j
  let f (t : 𝓞 K) := X.coord (A.chart hg (u t)) i
  have hr : OnRays s f :=
    (((X.graded _).mp (A.product_path v j le_rfl) i).raise (A.bound i)).rays
  have hh (t : 𝓞 K) : Denom 1 (f (0 + (q:𝓞 K)*t)) := by
    have hi (l : X.I) : ∃ z : ℤ, u (0 + (q:𝓞 K)*t) l = z := by
      obtain ⟨a,ha⟩ := hv l
      refine ⟨a * e t j,?_⟩
      change v l * (e (0 + (q:𝓞 K)*t) j : ℝ) = _
      rw [zero_add,← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,
        Int.cast_mul,Int.cast_natCast,← mul_assoc,mul_comm (v l),ha]
    obtain ⟨z,hz⟩ := (hg _).mp ((A.chart_grid hg _).mpr hi) i
    exact ⟨z,by rw [Nat.cast_one,one_mul]; exact hz⟩
  have he : u (timeBasis e j) = v := by
    funext l
    simp [u,rawTime,timeBasis]
  simpa only [f,he] using inverse_values hr hq 0 hh (timeBasis e j)

theorem rational_transfer (hg : X.ExactGrid) {γ : 𝓞 K → X.G}
    (h : PositiveRational e (A.chart hg).symm Q γ) :
    PositiveRational e X.coord (Interpolation.gridCost 1 Q s) γ := by
  obtain ⟨q,hq,hq',hh⟩ := h
  refine ⟨Interpolation.gridCost 1 q s,Interpolation.gridCost_pos Nat.one_pos hq,?_,?_⟩
  · exact Nat.mul_le_mul_left 1 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hq') _)
  intro t ht i
  simpa only [Equiv.apply_symm_apply] using A.chart_denom hg hq (hh t ht) i

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
