module

public import SarnakK.MixedKFrequency

/-!
# Converting the central slab constraint into a single high-frequency resonance

The argument does not count integer translates or partition the vertex marks.
It uses only boundedness of the actual error and the exact integrality of the
right factor. One denominator works on the entire subgraph.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def pair (a b : ι → ℝ) := ∑ j, a j * b j

def defect (W : κ → ι → ℝ) (c : κ → ℤ) (Δ : ι → ℝ) (i : κ) :=
  (c i:ℝ) - pair (W i) Δ

theorem transpose_pair (W : κ → ι → ℝ) (k : κ → ℤ) (Δ : ι → ℝ) :
    pair (transposed W k) Δ = ∑ i, (k i:ℝ)*pair (W i) Δ := by
  unfold pair transposed
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem resonance_identity (a Δ : ι → ℝ) (b : κ → ℝ) (W : κ → ι → ℝ)
    (c k : κ → ℤ) (n : ℕ) (t : ℝ) :
    (n:ℝ)*t + pair (frequency a W n k) Δ - ((∑ i, k i*c i : ℤ):ℝ) =
      (n:ℝ)*(t + pair a Δ - pair b (defect W c Δ)) +
      ∑ i, (n*b i - (k i:ℝ))*defect W c Δ i := by
  have he : pair (frequency a W n k) Δ = (n:ℝ)*pair a Δ + pair (transposed W k) Δ := by
    simp [pair,frequency,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [he,transpose_pair]
  push_cast
  rw [mul_sub,mul_add,show pair b (defect W c Δ) = ∑ i, b i * defect W c Δ i from rfl,
    Finset.mul_sum,add_assoc ((n:ℝ)*t) ((n:ℝ)*pair a Δ) _ |>.symm]
  have hsum : (∑ i, (k i:ℝ)*pair (W i) Δ) - (∑ i, (k i:ℝ)*c i) =
      (∑ i, (n*b i - (k i:ℝ))*defect W c Δ i) -
      ∑ i, (n:ℝ)*(b i * defect W c Δ i) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold defect
    ring
  linarith only [hsum]

variable {A : Type} {E : Finset A} {W : κ → ι → ℝ} {a : ι → ℝ} {b : κ → ℝ}
  {Δ : A → ι → ℝ} {t : A → ℝ} {V η : ℝ}

def Slab (E : Finset A) (W : κ → ι → ℝ) (Δ : A → ι → ℝ)
    (t : A → ℝ) (a : ι → ℝ) (b : κ → ℝ) (V η : ℝ) : Prop :=
  ∀ e ∈ E, ∃ c : κ → ℤ, ‖defect W c (Δ e)‖ ≤ V ∧
    |t e + pair a (Δ e) - pair b (defect W c (Δ e))| ≤ η

def loss (κ : Type) [Fintype κ] (N H : ℕ) (V η : ℝ) :=
  (N:ℝ)*η + (Fintype.card κ:ℝ)*(1/H*V)

theorem Slab.resonance (hs : Slab E W Δ t a b V η) (hnorm : max ‖a‖ ‖b‖ = 1)
    {m H : ℕ} (hm : 2 ≤ m) (hh : 0 < H)
    (hw : separated W (m*H^Fintype.card κ)) :
    let N := m*H^Fintype.card κ
    ∃ n : ℕ, m ≤ n ∧ n ≤ N ∧ ∃ u : ι → ℝ,
      (m:ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ upper κ N ‖W‖ ∧
      ∀ e ∈ E, ∃ z : ℤ, |(n:ℝ)*t e + pair u (Δ e) - z| ≤ loss κ N H V η := by
  intro N
  obtain ⟨n,hn,hn',k,hk⟩ := approximate b m H hh
  obtain ⟨hu,hu'⟩ := frequency_bounds hnorm hm hh hn hn' hk hw
  refine ⟨n,hn,hn',frequency a W n k,hu,hu',fun e he => ?_⟩
  obtain ⟨c,hc,hres⟩ := hs e he
  refine ⟨∑ i, k i*c i,?_⟩
  rw [resonance_identity _ _ b]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul (Nat.cast_le.mpr hn') hres (abs_nonneg _) (Nat.cast_nonneg _)
  apply sum_bound
  intro i
  rw [abs_mul]
  have hc' := (norm_le_pi_norm _ i).trans hc
  rw [Real.norm_eq_abs] at hc'
  exact mul_le_mul (hk i) hc' (abs_nonneg _) (by positivity)

end SarnakK.MixedCentral
