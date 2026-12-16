module

public import SarnakK.MarkWaveRange

/-!
# From individual positive-rank letter estimates to both side ranges

The finite maximum over the fixed target dictionary does not affect
the growth class. All other bounds may vary with the input index.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {A : BallSupply K} {T : Finset Letter} {Φ : Finset Letter → ℕ → Prop}

theorem positive_range (h : ∀ b ∈ T, 0 < b.data.dim → LetterRangeWhere A e b Φ)
    {v : ℕ → ℕ} (hv : TowerBound v) (hp : ∀ n, 0 < v n) :
    ∃ t : ℕ → ℕ, TowerBound t ∧ ∀ n i : ℕ, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
        A.Cell i ξ (v n : ℝ)⁻¹ P → SideRange i h →
        ∀ {k : ℕ} {τ : ℝ}, k ≤ v n → ∀ {U : Finset Letter}, (∀ a ∈ U, SmallLetter a (v n)) →
        (∃ w ≤ v n, Φ U w) →
        steps τ ≤ v n → PositiveComparison e T U k P (2^i*h) τ (ratio K i) (v n:ℝ)⁻¹ := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨_,TowerBound.const 1,?_⟩
    intro n i hi P _ ξ l hc hl k τ hk U hu hΦ hs z b hb
    exact (Finset.notMem_empty b hb).elim
  | @insert b T _ ih =>
    obtain ⟨t,ht,ht'⟩ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    by_cases hb : 0 < b.data.dim
    · obtain ⟨g,hg,hg'⟩ := h b (Finset.mem_insert_self ..) hb v hv hp
      refine ⟨_,ht.maximum hg,?_⟩
      intro n i hi P _ ξ l hc hl k τ hk U hu hΦ hs z a ha hd
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hg' n i ((le_max_right ..).trans hi) hc hl hk hu hΦ z (steps_pos τ) hs
      exact ht' n i ((le_max_left ..).trans hi) hc hl hk hu hΦ hs z a ha hd
    refine ⟨t,ht,?_⟩
    intro n i hi P _ ξ l hc hl k τ hk U hu hΦ hs z a ha hd
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact (hb hd).elim
    exact ht' n i hi hc hl hk hu hΦ hs z a ha hd

theorem RangeProbeWhere.rows (h : RangeProbeWhere A e T Φ)
    (hT : ∀ b ∈ T, 0 < b.data.dim → LetterRangeWhere A e b Φ) :
    RangeRows A e (latticeWaves e T) := by
  intro C hC u hu hp
  obtain ⟨U,v,t,τ,hv,ht,hτ,hτ',hU,hΦ,hd⟩ := h C hC u hu hp
  obtain ⟨a,ha⟩ := alphabet_bound T
  obtain ⟨g,hg,hg'⟩ := allowance_bound T C hu hτ hτ'
  let w := fun n => v n + a
  have hw : TowerBound w := hv.add (TowerBound.const a)
  have hs := steps_bound hτ hτ'
  let q := fun n => u n + g n + steps (τ n) + steps (τ n)*w n + w n + w n
  have hq : TowerBound q := ((((hu.add hg).add hs).add (hs.mul hw)).add hw).add hw
  have h₁ : ∀ n, u n ≤ q n := fun n => by unfold q; omega
  have h₂ : ∀ n, 0 < q n := fun n => (hp n).trans_le (h₁ n)
  obtain ⟨l,hl,hl'⟩ := positive_range hT hq h₂
  obtain ⟨r,hr,hr'⟩ := base_range e A hq h₂
  refine ⟨_,(ht.maximum hl).maximum hr,?_⟩
  intro n i hi k hk hk' P _ ξ m H hm
  obtain ⟨⟨hit,hil⟩,hir⟩ := (max_le_iff.mp hi).imp_left max_le_iff.mp
  have hc : A.Cell i ξ (q n:ℝ)⁻¹ P := by
    have hv' := inv_anti₀ (Nat.cast_pos (α := ℝ) |>.mpr (hp n)) (Nat.cast_le.mpr (h₁ n))
    exact ⟨H.1,H.2.1,(div_le_div_of_nonneg_right hv' (by positivity)).trans H.2.2.1,H.2.2.2⟩
  have hU' (b) (hb : b ∈ U n) := (hU n b hb).mono (show v n ≤ w n by unfold w; omega)
  have hT' (b) (hb : b ∈ T) := (ha b hb).mono (show a ≤ w n by unfold w; omega)
  have h₃ := hk'.trans (h₁ n)
  have h₄ : 1 ≤ C*(u n:ℝ) :=
    one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast hp n)
  have h₅ : (q n:ℝ)⁻¹ ≤ allowance T (τ n) (C*u n) :=
    (inv_le_comm₀ (Nat.cast_pos.mpr (h₂ n)) (allowance_pos T (hτ n) h₄)).mpr
      ((hg' n).trans (Nat.cast_le.mpr (by unfold q; omega)))
  obtain ⟨j,hj,hj'⟩ := hΦ n
  have hy := hl' n i hil hc hm h₃
    (fun b hb => (hU' b hb).mono (show w n ≤ q n by unfold q; omega))
    ⟨j,by unfold q w; omega,hj'⟩ (show steps (τ n) ≤ q n by unfold q; omega)
  have hz := hy.product (hr' n i hir hc hm) hT' hU' h₃
    (by unfold q; omega) (by unfold q; omega) (h₂ n) h₅
  exact rows_of_comparison hz.compares H.prime (hτ n) (ratio_pos i).le h₄
    (hd n i hit k hk hk' H hm)

end SarnakK.PrimeTransfer.MarkWave
