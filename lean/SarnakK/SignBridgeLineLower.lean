module

public import SarnakK.SignBridgeLineMean
public import SarnakK.SignBridgePrimeBoxes
public import SarnakK.SignBridgeCellMass
public import SarnakK.SignBridgeLocalProbe

/-!
# From a single selected prime to the positive line test
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {A : BallSupply K} {k s P h j R : ℕ}

theorem line_comparison (e : Coordinates K) (A : BallSupply K) (s : ℕ) (hs : 0 < s) :
    ∃ C : ℕ, ∃ L : ℝ, 1 ≤ C ∧ 0 < L ∧
    ∀ P : ℕ, A.T P ⊆ primeBox e C P ∧
      ∀ {h j k R : ℕ}, 2*C ≤ h → 4*(s*k)*C ≤ R → j*R ≤ 2*h →
      ∀ [Fintype (ModRing K (period (P*h)))], ∀ p ∈ A.T P,
        ∀ [Fintype (LatticeClass p)], ∀ (hk : 0 < k) (f : 𝓞 K → ℂ),
        sliceAverage (cube e (P*h)) p s f ≤
          L * lineTest e (P*h) j s hk f p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨C,hC,h₁⟩ := prime_boxes A e
  obtain ⟨B,hB,h₂⟩ := sliceAverage_scale_uniform e n
  let D := max C ⌈B⌉₊
  have hd : C ≤ D := le_max_left _ _
  have hd' : B ≤ (D:ℝ) := Nat.ceil_le.mp (le_max_right _ _)
  have hb (P) : A.T P ⊆ primeBox e D P := by
    intro p hp
    rw [primeBox,mem_centredBox]
    intro i
    exact ((mem_centredBox _ _ _).mp ((h₁ P).1 hp) i).trans
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)))
  refine ⟨D,normalization dK (n+1) (2*B),hC.trans hd,normalization_pos _ _ (by positivity),
    fun P => ⟨hb P,?_⟩⟩
  intro h j k R hh hR hj fin p hp _ hk f
  have hP := ((A.full P _).mp hp).1
  have hpos : 0 < h := lt_of_lt_of_le (by have : 0 < D := hC.trans hd; positivity) hh
  have hD : 4*(C*P) ≤ 2*(P*h) := by
    have h := Nat.mul_le_mul_right (2*P) ((Nat.mul_le_mul_left 2 hd).trans hh)
    convert h using 1 <;> ring
  have hs' : B*P ≤ ((P*h:ℕ):ℝ) := by
    have hd₁ := (Nat.le_mul_of_pos_left D (show 0<2 by decide)).trans hh
    rw [Nat.cast_mul,mul_comm (P:ℝ)]
    exact mul_le_mul_of_nonneg_right (hd'.trans (Nat.cast_le.mpr hd₁)) (by positivity)
  exact line_lift (Nat.mul_pos hP hpos) hD hP (A.bounds P p hp).2.1
    ((h₁ P).2 _ hp).some hk (jump_room hs hR hj (hb _ hp)) hB n f
    (h₂ A _ _ hs' p hp f)

end SarnakK.PrimeTransfer.MarkWave.Short
