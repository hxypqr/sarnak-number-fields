module

public import SarnakK.RealizeKPairClass
public import SarnakK.RealizeKPairQuotient

/-!
# Two simultaneous logarithmic row systems for a graph code

Both vertex maps use the same quotient law. The right map is
precomposed with the graph automorphism. A single positive integer
depending on the code clears the logarithmic rows of both maps.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev GraphLie SimLift Matrix
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D B A q r : ℕ}
    {h : NilSize M s D} {I : Type}

def codeDen (c : GraphCode I B) := max 1 (entry c.1).natAbs

theorem entry_bound (e : Entry B) : (entry e).natAbs ≤ B := by
  unfold entry
  have := e.isLt
  omega

theorem codeDen_pos (c : GraphCode I B) : 0 < codeDen c :=
  le_max_left 1 _

theorem codeDen_le (c : GraphCode I B) (hb : 1 ≤ B) : codeDen c ≤ B :=
  max_le hb (entry_bound _)

theorem code_clear (c : GraphCode I B) (i j : I) :
    ∃ z : ℤ, z.natAbs ≤ B ∧ (codeDen c:ℝ) * realRows (decode c) i j = z := by
  simp only [realRows_apply,decode,Matrix.of_apply,Rat.cast_div,Rat.cast_intCast]
  rcases lt_trichotomy (entry c.1) 0 with hn|hz|hp
  · have he : (codeDen c:ℤ) = -entry c.1 := by unfold codeDen; omega
    have hh : (entry c.1:ℝ) ≠ 0 := by exact_mod_cast hn.ne
    refine ⟨-entry (c.2 i j),by simpa only [Int.natAbs_neg] using entry_bound (c.2 i j),?_⟩
    rw [← Int.cast_natCast,he,Int.cast_neg,Int.cast_neg,neg_mul,mul_div_cancel₀ _ hh]
  · exact ⟨0,by simp,by simp [hz]⟩
  have he : (codeDen c:ℤ) = entry c.1 := by unfold codeDen; omega
  have hh : (entry c.1:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  exact ⟨entry (c.2 i j),entry_bound _,by rw [← Int.cast_natCast,he,mul_div_cancel₀ _ hh]⟩

def RowAt (h : NilSize M s D) (q A : ℕ) (f : M.G → ℝ) :=
  ∃ z : Fin p.dim → ℤ, (∀ i, (z i).natAbs ≤ A) ∧
    ∀ x, (q:ℝ) * f x = ∑ i, (z i:ℝ) * logarithm h x i

structure LinearQuotient (h : NilSize M s D) (L : SkewLaw r) (q A : ℕ)
    (π : M.G → (Fin r → ℝ) × ℝ) : Prop where
  qpos : 0 < q
  first : ∀ i, RowAt h q A (fun x => (π x).1 i)
  second : RowAt h q A (fun x => (π x).2)
  map_mul : ∀ x y, π (x*y) = TwoStep.mul L.B (π x) (π y)
  onto : Function.Surjective (fun x => (π x).1)

theorem RowAt.scale {f : M.G → ℝ} (ht : RowAt h 1 A f) {C : ℕ} (hc : q*A ≤ C) :
    RowAt h q C f := by
  obtain ⟨z,hz,he⟩ := ht
  refine ⟨fun i => (q:ℤ) * z i,fun i => ?_,fun x => ?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left q (hz i)).trans hc
  simp only [Nat.cast_one,one_mul] at he
  simp only [he,Finset.mul_sum,Int.cast_mul,Int.cast_natCast,mul_assoc]

theorem RowAt.precompose {f : M.G → ℝ} (ht : RowAt h 1 A f)
    {φ : M.G ≃* M.G} {c : GraphCode (Fin p.dim) B} (hi : Implements h φ (decode c)) :
    RowAt h (codeDen c) (p.dim * (A*B)) (f ∘ φ) := by
  obtain ⟨z,hz,he⟩ := ht
  simp only [Nat.cast_one,one_mul] at he
  choose Y hY hy using code_clear c
  refine ⟨fun j => ∑ i, z i * Y i j,fun j => ?_,fun x => ?_⟩
  · refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin p.dim, A*B := Finset.sum_le_sum fun i _ => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hz i) (hY i j)
      _ = _ := by simp
  simp only [Function.comp_apply,he,hi x,Matrix.mulVec,dotProduct,Finset.mul_sum,Int.cast_sum,
    Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hy]
  ring

end SarnakK.PrimeTransfer.MarkWave.NilPair
