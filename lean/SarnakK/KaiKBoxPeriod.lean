module

public import SarnakK.KaiKBoxExtract
public import SarnakK.SignBridgeGraphPiece

/-!
# Reindexing the overlap and removing both periodic multipliers
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K]
local notation "G" => 𝓞 K

open ColourMatrix

def crossTest {ι : Type} (F : ι → G → ℂ) (i j : ι) (p q n : G) :=
  F i (p*n) * conj (F j (q*n))

variable {ι : Type}

theorem crossTest_bound {f : ι → G → ℂ} (hf : ∀ i n, ‖f i n‖ ≤ 1) (i j : ι) (p q n : G) :
    ‖crossTest f i j p q n‖ ≤ 1 := by
  rw [crossTest, norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf i _)).trans (hf j _)

private theorem reduce_mul_shift {u d : ℕ} (hu : u ∣ d) (p n t : G) :
    reduceLabel K u (p*(n+d*t)) = reduceLabel K u (p*n) := by
  have hz : reduceLabel K u (u:G) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨b,rfl⟩ := hu
  rw [Nat.cast_mul, map_mul, map_add, map_mul, map_mul, hz, zero_mul, zero_mul, add_zero, map_mul]

theorem crossTest_period {ψ : ι → G → ℂ} {D : ℕ} (hψ : WindowPeriod ψ D) (i j : ι) (p q : G) :
    ∃ d : ℕ, 0 < d ∧ d ≤ D^2 ∧ ∀ n t : G,
      crossTest ψ i j p q (n+d*t) = crossTest ψ i j p q n := by
  obtain ⟨a,ha,ha',h₁⟩ := (hψ i).2
  obtain ⟨b,hb,hb',h₂⟩ := (hψ j).2
  refine ⟨a*b, by positivity, by rw [sq]; gcongr, ?_⟩
  intro n t
  unfold crossTest
  rw [h₁ _ _ (reduce_mul_shift (dvd_mul_right a b) p n t),
    h₂ _ _ (reduce_mul_shift (dvd_mul_left b a) q n t)]

theorem plain_eq_crossTest (T : Finset G) {Z R : Finset G} (idx : ↥Z → ι)
    (I : ι → Set G) (ψ f : ι → G → ℂ)
    (a : (↥Z × ↥R) × (↥Z × ↥R)) :
    let i := idx a.1.1
    let j := idx a.2.1
    let p := a.1.2.val
    let q := a.2.2.val
    plain (windowPull T R 1 (fun z => piece I ψ f (idx z))) a =
      ∑ n ∈ T.filter (fun n => p*n ∈ I i ∧ q*n ∈ I j),
        crossTest ψ i j p q n * crossTest f i j p q n := by
  dsimp only
  simp only [plain, windowPull, Pi.one_apply, Complex.ofReal_one, one_mul]
  rw [Finset.sum_coe_sort T (fun n => piece I ψ f (idx a.1.1) (a.1.2.val*n) *
    conj (piece I ψ f (idx a.2.1) (a.2.2.val*n))), Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : a.1.2.val*n ∈ I (idx a.1.1) <;>
    by_cases h' : a.2.2.val*n ∈ I (idx a.2.1) <;>
      simp [piece,h,h',crossTest]
  ring

end SarnakK.PrimeTransfer.MarkGraph
