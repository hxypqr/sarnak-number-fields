module

public import SarnakK.SignBridgeLimits
public import SarnakK.SignBridgeProduct
public import SarnakK.RaisingBridgeDictionary

/-!
# A polynomial net allowing slow variation of the harmonic factor

Each real word is a unit-bounded signed atom multiplied pointwise by
a factor in the unit interval. The factor may vary on the block, but
only within a prescribed distance of one scalar. A single quantized
scalar and a single atom name then cover the entire word.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open PrimeTransfer OrdinaryLaw
open scoped Classical

variable {V T : Type} {U : Set (V → ℂ)} {ρ : ℝ}

def tube (U : Set (V → ℂ)) (ρ : ℝ) : Set (V → ℝ) :=
  {F | ∃ f, SignedAtom U f ∧ ∃ r : V → ℝ, ∃ t ∈ Set.Icc (0:ℝ) 1,
    ∀ x, r x ∈ Set.Icc (0:ℝ) 1 ∧ |r x - t| ≤ ρ ∧ F x = r x * (f x).re}

theorem tube_zero (U : Set (V → ℂ)) (hρ : 0 ≤ ρ) : (0 : V → ℝ) ∈ tube U ρ :=
  ⟨0,Or.inl rfl,0,0,⟨le_rfl,zero_le_one⟩,fun _ => by simp [hρ]⟩

theorem tube_bound (hu : ∀ f ∈ U, ∀ x, ‖f x‖ ≤ 1) : ∀ F ∈ tube U ρ, ∀ x, |F x| ≤ 1 := by
  rintro F ⟨f,hf,r,t,_,h⟩ x
  rw [(h x).2.2,abs_mul,abs_of_nonneg (h x).1.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h x).1.2).trans
    ((Complex.abs_re_le_norm _).trans (hf.unit_bound hu x))

def codeValue {N : ℕ} (i : Fin (N+1)) : ℝ := i.val / (N:ℝ)

theorem codeValue_mem {N : ℕ} (hN : 0 < N) (i : Fin (N+1)) : codeValue i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold codeValue; positivity, (div_le_one (by positivity : 0 < (N:ℝ))).mpr
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))⟩

theorem codeValue_near {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin (N+1), |t - codeValue i| ≤ (N:ℝ)⁻¹ := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have ht' : 0 ≤ t * N := mul_nonneg ht.1 hp.le
  have hb : ⌊t * N⌋₊ ≤ N :=
    Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ht').trans (mul_le_of_le_one_left hp.le ht.2))
  refine ⟨⟨_,Nat.lt_succ_of_le hb⟩,?_⟩
  change |t - (⌊t*N⌋₊ : ℝ) / N| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Nat.floor_le ht'))),
    ← one_div,sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
  linarith only [Nat.lt_floor_add_one (t*N)]

def tubeCode (N : ℕ) (D : SignedCover U T ρ) (j : Fin (N+1) × T) (x : V) : ℂ :=
  (codeValue j.1 * (D.word j.2 x).re : ℝ)

theorem tube_net {N : ℕ} (hN : 0 < N) (D : SignedCover U T ρ)
    (hu : ∀ f ∈ U, ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (hη : 2*ρ + (N:ℝ)⁻¹ ≤ η) :
    WordNet (tube U ρ) (tubeCode N D) η := by
  constructor
  · intro j x
    rw [tubeCode,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (codeValue_mem hN j.1).1]
    have hb := (D.cost j.2).testing (fun f => (f x).re) zero_le_one rfl
      (fun r X => by simp) (fun _ _ => by simp)
      (fun f hf => (Complex.abs_re_le_norm _).trans (hu f hf x))
    rw [one_mul] at hb
    exact (mul_le_of_le_one_left (abs_nonneg _) (codeValue_mem hN j.1).2).trans hb
  · rintro F ⟨f,hf,r,t,ht,hr⟩
    obtain ⟨i,hi⟩ := codeValue_near hN ht
    obtain ⟨j,hj⟩ := D.cover f hf
    refine ⟨(i,j),fun x => ?_⟩
    have hg : |(f x).re - (D.word j x).re| ≤ ρ := by
      rw [abs_sub_comm,← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hj x)
    have hv := codeValue_mem hN i
    have h₁ : |(r x - codeValue i) * (f x).re| ≤ ρ + (N:ℝ)⁻¹ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((Complex.abs_re_le_norm _).trans (hf.unit_bound hu x))).trans
        ((abs_sub_le _ t _).trans (add_le_add (hr x).2.1 hi))
    have h₂ : |codeValue i * ((f x).re - (D.word j x).re)| ≤ ρ := by
      rw [abs_mul,abs_of_nonneg hv.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans hg
    change ‖(F x : ℂ) - ((codeValue i * (D.word j x).re : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,(hr x).2.2,
      show r x * (f x).re - codeValue i * (D.word j x).re =
        (r x - codeValue i) * (f x).re + codeValue i * ((f x).re - (D.word j x).re) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith only [hη]))

end SarnakK.WeightedDescent.Harmonic
