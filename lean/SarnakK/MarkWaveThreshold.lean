module

public import SarnakK.MarkWaveTable

/-!
# A polynomial threshold for the zero-kernel comparison

For a partition of size at most u a simultaneous bound to precision
1/u, outside exceptional density 1/u, holds after a threshold M u⁴.
The partition can be selected separately on every finite cube.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Filter
open scoped Classical

variable {D V L : Type} [Fintype V] [Fintype L] {R : D → Type}

def Accurate (π : V → L) (q : ∀ d, V → R d) (d : D) (r : R d) (t : ℝ) : Prop :=
  ∀ f, Majorized π f 1 (t/2) →
    ∑ x : Slice q d r, f x.val ≤ fraction q d r * ∑ v, f v + t * size q d r

theorem accurate_of_good [Nonempty V] {π : V → L} {q : ∀ d, V → R d}
    {d : D} {r : R d} {u : ℝ} (hu : 0 < u) (hl : (Fintype.card L:ℝ) ≤ u)
    (h : TableGood π q d r (1/(2*u^2))) : Accurate π q d r u⁻¹ := by
  intro f hf
  refine (h.majorant hf).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (size_nonneg ..)))
  rw [mul_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ 1/(2*u^2)))).trans_eq ?_
  field_simp
  ring

theorem density_threshold {C u i v L : ℝ} (hc : 0 ≤ C) (hu : 0 < u)
    (hi : 0 ≤ i) (hl : L ≤ u) (h₀ : 2*C*u^4 ≤ i)
    (h : 1/(2*u^2) * v ≤ L * (C*1/(i+1)^2)) : v ≤ u⁻¹ := by
  have h₁ : 2*C*u^4 ≤ (i+1)^2 := h₀.trans (by nlinarith)
  have h₂ := h.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  refine le_of_mul_le_mul_left (h₂.trans ?_) (by positivity : 0 < 1/(2*u^2))
  field_simp
  linarith only [h₁]

variable {K : Type} [Field K] [NumberField K]

def GoodPartition (e : Coordinates K) (i u : ℕ) (P : Finset (𝓞 K))
    [∀ d, Fintype (PrimeAlphabet P d)] (N : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ u → ∀ π : ↥(cube e N) → I,
    ∃ E : ∀ d, PrimeAlphabet P d → Prop, density (ratio K i) E ≤ (u:ℝ)⁻¹ ∧
      ∀ d r, ¬ E d r → Accurate π (cubeClasses e P N) d r (u:ℝ)⁻¹

theorem table_threshold (e : Coordinates K) (A : BallSupply K) :
    ∃ M : ℕ, ∀ i u : ℕ, 0 < u → M*u^4 ≤ i →
      ∀ {ξ c : ℝ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)], A.Cell i ξ c P →
      ∀ {N : ℕ}, 2^i*(i+1)^7 ≤ N → GoodPartition e i u P N := by
  obtain ⟨C,hC,h⟩ := simultaneous_rows e A
  obtain ⟨i₀,h₀⟩ := eventually_atTop.1 h
  let M := max i₀ ⌈2*C⌉₊
  refine ⟨M,?_⟩
  intro i u hu hi ξ c P _ H N hN I _ hI π
  have ht : i₀ ≤ i :=
    (le_max_left _ _).trans ((Nat.le_mul_of_pos_right M (by positivity)).trans hi)
  have hh : 2*C*(u:ℝ)^4 ≤ i := by
    have hl : 2*C ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (u:ℝ)^4)).trans
      (by exact_mod_cast hi)
  have hf : ∀ l x, |indicator π l x| ≤ 1 := by
    intro l x
    unfold indicator
    split <;> simp
  obtain ⟨E,hE,he⟩ := h₀ i ht H hN (indicator π) zero_le_one hf
    (by positivity : 0 ≤ 1/(2*(u:ℝ)^2))
  have hn : 0 < N := (by positivity : 0 < 2^i*(i+1)^7).trans_le hN
  have : Nonempty ↥(cube e N) := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe,card_cube]; positivity)
  exact ⟨E,density_threshold hC (Nat.cast_pos.mpr hu) (Nat.cast_nonneg _) (Nat.cast_le.mpr hI) hh hE,
    fun d r hr => accurate_of_good (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr hI) (he d r hr)⟩

theorem table_tower (e : Coordinates K) (A : BallSupply K)
    {u : ℕ → ℕ} (hu : TowerBound u) (hp : ∀ n, 0 < u n) :
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ n i : ℕ, T n ≤ i →
      ∀ {ξ c : ℝ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)], A.Cell i ξ c P →
      ∀ {N : ℕ}, 2^i*(i+1)^7 ≤ N → GoodPartition e i (u n) P N := by
  obtain ⟨M,hM⟩ := table_threshold e A
  exact ⟨_,(TowerBound.const M).mul (hu.pow 4),fun n i hi => hM i _ (hp n) hi⟩

end SarnakK.PrimeTransfer.MarkWave
