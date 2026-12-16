module

public import SarnakK.RaisingBridgeKernelChart

/-!
# Integer multiples in real coordinates

Extracting one or two factors from a monomial gives the divisibility
needed for the vertical coordinate and for the mixed group-law terms.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open MvPolynomial
open scoped Classical

def IntegerMultiple (m : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, x = (m:ℝ) * z

namespace IntegerMultiple

variable {m n b : ℕ} {x y : ℝ} {ι : Type}

theorem zero (m : ℕ) : IntegerMultiple m 0 := ⟨0,by simp⟩

theorem one : IntegerMultiple 1 1 := ⟨1,by simp⟩

theorem int (z : ℤ) : IntegerMultiple 1 z := ⟨z,by simp⟩

theorem add (hx : IntegerMultiple m x) (hy : IntegerMultiple m y) :
    IntegerMultiple m (x+y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u+v,by rw [Int.cast_add,mul_add]⟩

theorem neg (hx : IntegerMultiple m x) : IntegerMultiple m (-x) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨-u,by rw [Int.cast_neg,mul_neg]⟩

theorem sub (hx : IntegerMultiple m x) (hy : IntegerMultiple m y) :
    IntegerMultiple m (x-y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : IntegerMultiple m x) (hy : IntegerMultiple n y) :
    IntegerMultiple (m*n) (x*y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u*v,by rw [Int.cast_mul,Nat.cast_mul]; ring⟩

theorem weaken (hx : IntegerMultiple m x) (h : n ∣ m) : IntegerMultiple n x := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := h
  exact ⟨(t:ℤ)*u,by rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_assoc]⟩

theorem plain (hx : IntegerMultiple m x) : IntegerMultiple 1 x := hx.weaken (one_dvd _)

theorem pow (hx : IntegerMultiple m x) (b : ℕ) : IntegerMultiple (m^b) (x^b) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨u^b,by rw [Int.cast_pow,Nat.cast_pow,mul_pow]⟩

theorem sum (S : Finset ι) {f : ι → ℝ} (h : ∀ i ∈ S, IntegerMultiple m (f i)) :
    IntegerMultiple m (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem prod (S : Finset ι) {f : ι → ℝ} {k : ι → ℕ}
    (h : ∀ i ∈ S, IntegerMultiple m (f i)) :
    IntegerMultiple (m^(∑ i ∈ S, k i)) (∏ i ∈ S, f i ^ k i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,pow_zero,Finset.prod_empty]; exact one
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,pow_add]
    exact ((h _ (Finset.mem_insert_self ..)).pow _).mul
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem rational {q : ℚ} (hb : q.den ∣ b) (hx : IntegerMultiple (b*n) x) :
    IntegerMultiple n (algebraMap ℚ ℝ q * x) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨a,rfl⟩ := hb
  refine ⟨q.num * a * u,?_⟩
  have hh : (q.den:ℝ) * algebraMap ℚ ℝ q = q.num := by
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ ℝ) q.den_mul_eq_num
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_mul,← hh]
  ring

theorem difference (p : MvPolynomial ι ℤ) {x : ι → ℝ} (hx : ∀ i, IntegerMultiple m (x i)) :
    IntegerMultiple m (p.eval₂ (Int.castRingHom ℝ) x - p.eval₂ (Int.castRingHom ℝ) 0) := by
  rw [eval₂_eq,eval₂_eq,← Finset.sum_sub_distrib]
  apply sum
  intro a _
  by_cases ha : a.support.Nonempty
  · obtain ⟨i,hi⟩ := ha
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : 1 ≤ ∑ j ∈ a.support, a j :=
      hpos.trans_le (Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi)
    have hm := (prod (k := fun j => a j) a.support (fun j _ => hx j)).weaken
      (dvd_pow_self _ (by omega))
    rw [Finset.prod_eq_zero (f := fun j => (0 : ι → ℝ) j ^ a j) hi,mul_zero,sub_zero]
    · exact ((int (p.coeff a)).mul hm).weaken (dvd_mul_left m 1)
    rw [Pi.zero_apply,zero_pow hpos.ne']
  rw [Finset.not_nonempty_iff_eq_empty.mp ha,Finset.prod_empty,Finset.prod_empty,sub_self]
  exact zero _

end IntegerMultiple
end SarnakK.PrimeTransfer
