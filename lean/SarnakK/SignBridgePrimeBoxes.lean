module

public import SarnakK.SignBridgeUnwrap
public import SarnakK.MarkWaveRepresentatives
public import SarnakK.SignBridgeSections

/-!
# One box enclosing both the prime directions and their residue sections
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

def primeBox (e : Coordinates K) (C P : ℕ) := centredBox e ((C:ℝ)*P)

theorem prime_boxes (A : BallSupply K) (e : Coordinates K) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ P, A.T P ⊆ primeBox e C P ∧
      ∀ p ∈ A.T P, Nonempty (SectionAt e (principal p) (C*P)) := by
  obtain ⟨c,hc,ht⟩ := MarkWave.multiplier_bound e
  obtain ⟨b,hb,hr⟩ := primes_raw e A
  obtain ⟨C,hC⟩ := exists_nat_gt (max c b)
  have h₁ := (le_max_left c b).trans hC.le
  have h₂ := (le_max_right c b).trans hC.le
  refine ⟨C,Nat.cast_pos (α:=ℝ) |>.mp (hc.trans_le h₁),fun P => ⟨?_,?_⟩⟩
  · intro p hp
    exact (raw_centred e (by positivity) p).mpr
      ((hr P _ hp).trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)))
  intro p hp
  obtain ⟨S⟩ := short_section e (prime_sign (A.bounds _ p hp).1).1 rfl
  refine ⟨S.rep,S.residue,fun r => ?_⟩
  have h : S.rep r ∈ centredBox e ((C*P:ℕ):ℝ) := by
    rw [raw_centred e (Nat.cast_nonneg _) _]
    obtain ⟨x,hx,hx'⟩ := S.small r
    rw [← hx',Nat.cast_mul]
    exact ((timeMul e p).le_opNorm _).trans
      (((mul_le_of_le_one_right (norm_nonneg _) hx).trans (ht A P p hp)).trans
        (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)))
  simpa only [Nat.floor_natCast] using (mem_centredBox _ _ _).mp h

variable {e : Coordinates K} {s k R j h C P : ℕ}

theorem line_room (hr : 4*(s*k)*C ≤ R) (hj : j*R ≤ 2*h) :
    2*(s*k)*(j*(C*P)) ≤ P*h := by
  have hb := Nat.mul_le_mul_right P ((Nat.mul_le_mul_left j hr).trans hj)
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
  convert hb using 1 <;> ring

theorem jump_room (hs : 0 < s) (hr : 4*(s*k)*C ≤ R) (hj : j*R ≤ 2*h)
    {p : 𝓞 K} (hp : p ∈ primeBox e C P) (t : Fin k) (i : Fin dK) :
    2*(e (t.val • j • p) i).natAbs ≤ P*h := by
  have hp' : (e p i).natAbs ≤ C*P := by
    simpa only [← Nat.cast_mul,Nat.floor_natCast] using (mem_centredBox _ _ _).mp hp i
  have ht : t.val ≤ s*k := t.isLt.le.trans (Nat.le_mul_of_pos_left _ hs)
  simp only [map_nsmul,Pi.smul_apply]
  simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
  refine le_trans ?_ (line_room (P := P) hr hj)
  rw [mul_assoc 2 (s*k)]
  gcongr

theorem pattern_room (hr : 4*(s*k)*C ≤ R) (hj : j*R ≤ 2*h)
    (p : 𝓞 K) (hp : p ∈ primeBox e C P) (w : Fin s → Flag k) (ω : Finset (Fin s))
    (i : Fin dK) : (e (coeff w ω • j • p) i).natAbs ≤ P*h := by
  have hp' : (e p i).natAbs ≤ C*P := by
    simpa only [← Nat.cast_mul,Nat.floor_natCast] using (mem_centredBox _ _ _).mp hp i
  have ht := coeff_bound w ω
  simp only [map_zsmul,map_nsmul,Pi.smul_apply]
  simp only [nsmul_eq_mul,zsmul_eq_mul,
    Int.natAbs_mul,Int.natAbs_natCast]
  refine le_trans ?_ (line_room (P := P) hr hj)
  exact Nat.mul_le_mul (ht.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) (Nat.mul_le_mul_left _ hp')

end SarnakK.PrimeTransfer.MarkWave.Short
