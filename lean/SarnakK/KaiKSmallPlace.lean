module

public import SarnakK.TimedBoxMass

/-!
# Counting elements of small norm by a disjoint translation

If the norm is at most m to the field degree then some archimedean
absolute value is at most m. Translates by distinct multiples of 3m
are disjoint on that set, even in a field with infinitely many units.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Slab
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {N m : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem small_place (hm : 0 < m) (x : 𝓞 K) (hx : (Ideal.span {x}).absNorm ≤ m^dK) :
    ∃ w : InfinitePlace K, w (x:K) ≤ m := by
  have hn : (Ideal.absNorm (Ideal.span {x}) : ℝ) = (|Algebra.norm ℚ (x : K)| : ℚ) := by
    rw [Ideal.absNorm_span_singleton,← Algebra.coe_norm_int,← Int.cast_abs,
      Rat.cast_intCast,← Int.natCast_natAbs,Int.cast_natCast]
  have hl : (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ (m:ℝ)^dK := by exact_mod_cast hx
  rw [hn,← InfinitePlace.prod_eq_abs_norm] at hl
  by_contra! h
  apply hl.not_gt
  calc
    (m:ℝ)^dK = ∏ w : InfinitePlace K, (m:ℝ)^w.mult := by
      rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]
    _ < _ := Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity)
      (fun w _ => pow_lt_pow_left₀ (h w) (by positivity) InfinitePlace.mult_pos.ne')
      Finset.univ_nonempty

theorem separate {w : InfinitePlace K} {x y : 𝓞 K} (hm : 0 < m)
    (hx : w (x:K) ≤ m) (hy : w (y:K) ≤ m)
    {i j : ℕ} (hij : i < j) :
    x + ((3*m*i:ℕ):𝓞 K) ≠ y + ((3*m*j:ℕ):𝓞 K) := by
  intro he
  have he' : x - y = ((3*m*(j-i):ℕ):𝓞 K) := by
    rw [Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left _ hij.le)]
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  have hn : w ((↑(x - y : 𝓞 K)):K) ≤ (m:ℝ)+m := by
    change w (algebraMap (𝓞 K) K (x-y)) ≤ _
    rw [map_sub,← InfinitePlace.norm_embedding_eq,map_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [InfinitePlace.norm_embedding_eq,InfinitePlace.norm_embedding_eq]
    exact add_le_add hx hy
  change w (algebraMap (𝓞 K) K (x-y)) ≤ _ at hn
  rw [he',map_natCast,InfinitePlace.map_natCast] at hn
  have hh : 3*m*(j-i) ≤ m + m := by exact_mod_cast hn
  have := (Nat.le_mul_of_pos_right (3*m) (Nat.sub_pos_of_lt hij)).trans hh
  omega

def width (e : Coordinates K) := 1 + 12 * ∑ j, (e 1 j).natAbs

def slice (e : Coordinates K) (N m : ℕ) (w : InfinitePlace K) :=
  (centredBox e N).filter fun x : 𝓞 K => w (x:K) ≤ m

theorem translated (e : Coordinates K) (hN : m*m ≤ 4*N)
    {x : 𝓞 K} (hx : x ∈ centredBox e N) {i : ℕ} (hi : i < m) :
    x + ((3*m*i:ℕ):𝓞 K) ∈ centredBox e (↑(width e * N):ℝ) := by
  rw [mem_centredBox,Nat.floor_natCast] at hx ⊢
  intro j
  rw [map_add,Pi.add_apply,← nsmul_one,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  have ha : 3*m*i ≤ 12*N := by nlinarith
  have hb : (e 1 j).natAbs ≤ ∑ k, (e 1 k).natAbs :=
    Finset.single_le_sum (f:=fun k => (e 1 k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  refine (Nat.add_le_add (hx j) (Nat.mul_le_mul ha hb)).trans_eq ?_
  unfold width
  ring

theorem slice_bound (e : Coordinates K) (hN : m*m ≤ 4*N) (hm : 0 < m)
    (w : InfinitePlace K) :
    (slice e N m w).card * m ≤ (centredBox e (↑(width e * N):ℝ)).card := by
  conv_lhs => rhs; rw [← Finset.card_range m]
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a => a.1 + ((3*m*a.2:ℕ):𝓞 K))
  · rintro ⟨x,i⟩ hi
    obtain ⟨hx,hi'⟩ := Finset.mem_product.mp hi
    exact translated e hN (Finset.mem_filter.mp hx).1 (Finset.mem_range.mp hi')
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
  have hx' := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
  have hy' := (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
  change x + ((3*m*i:ℕ):𝓞 K) = y + ((3*m*j:ℕ):𝓞 K) at he
  rcases lt_trichotomy i j with h | rfl | h
  · exact (separate hm hx' hy' h he).elim
  · exact Prod.ext (add_right_cancel he) rfl
  · exact (separate hm hy' hx' h he.symm).elim

end SarnakK.PrimeClasses.Kai.Slab
