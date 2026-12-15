module

public import SarnakK.PrimeWordLimit
public import SarnakK.FiniteLaw
public import SarnakK.PrimeOnly
public import SarnakK.MarkedAverage

/-!
# The prime average after removal of divisibility marks

The same dictionary word supplies every shifted site. At this stage
only its unshifted restriction to the horizontal box must be uniform.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {ι : Type}

def primeWord (s : Finset ι) (a : ι → 𝓞 K) (u : 𝓞 K → ℂ)
    (f : 𝓞 K → ℝ) (p x : 𝓞 K) : ℂ :=
  u p * ∏ k ∈ s, (f (x + a k * p) : ℂ)

omit [NumberField K] in
theorem primeWord_le (s : Finset ι) (a : ι → 𝓞 K) (u : 𝓞 K → ℂ)
    (f : 𝓞 K → ℝ) (p x : 𝓞 K) (hu : ‖u p‖ ≤ 1) (hf : ∀ t, |f t| ≤ 1) :
    ‖primeWord s a u f p x‖ ≤ 1 := by
  rw [primeWord, norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hu
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hf _

def PrimeScale (e : Coordinates K) (T A B : Finset (𝓞 K)) (H : ℕ) (d C : ℝ) : Prop :=
  0 < H ∧ (∀ y ∈ A, ∀ i, (e y i).natAbs < H) ∧ (∀ x ∈ B, ∀ i, (e x i).natAbs < H) ∧
  T ⊆ A ∧ 0 < T.card ∧ 0 < B.card ∧ 0 < d ∧
  (∀ p ∈ T, Prime (Ideal.span ({p} : Set (𝓞 K)))) ∧
  (∀ p ∈ T, d ≤ Real.log (Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) : ℝ)) ∧
  ((H : ℝ) ^ Module.finrank ℚ K) ^ 2 ≤ C * ((T.card : ℝ) * B.card * d)

theorem prime_only_limit (e : Coordinates K) (s : Finset ι) (hs : 2 ≤ s.card)
    (j : ι) (hj : j ∈ s) (a : ι → 𝓞 K) (ha : a j = 0) (hinj : Set.InjOn a ↑s)
    (A : ℝ → Finset (𝓞 K)) (hk : PrimeMixedInput K A s.card)
    {α : Type} {l : Filter α} {Z : α → Type} [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    {r : α → ℝ} (hr : Tendsto r l atTop)
    (H : α → ℕ) (T B : α → Finset (𝓞 K)) (d : α → ℝ) {C : ℝ}
    (hscale : ∀ᶠ n in l, PrimeScale e (T n) (A (r n)) (B n) (H n) (d n) C)
    (u : α → 𝓞 K → ℂ) (hu : ∀ᶠ n in l, ∀ p ∈ T n, ‖u n p‖ ≤ 1)
    (f : ∀ n, Z n → 𝓞 K → ℝ) (hf : ∀ᶠ n in l, ∀ z x, |f n z x| ≤ 1)
    (m : ℕ) (hm : s.card ≤ m+2)
    (hw : Tendsto (fun n => 𝔼 z, boxUniformity (B n) (m+2) (f n z)) l (𝓝 0)) :
    Tendsto (fun n => 𝔼 z, ‖𝔼 p : ↥(T n), 𝔼 x : ↥(B n),
      primeWord s a (u n) (f n z) p.val x.val‖) l (𝓝 0) := by
  let b (n : α) (_z : Z n) := primeOnly (T n) (d n) (u n)
  let W (n : α) (z : Z n) (_k : ι) (x : 𝓞 K) := (f n z x : ℂ)
  let V (n : α) (z : Z n) :=
    latticeCorrelation s a (H n) (A (r n)) (B n) (b n z) (W n z)
  have hv : Tendsto (fun n => 𝔼 z, ‖V n z‖) l (𝓝 0) := by
    apply finite_averaging_limit _ V hw
    intro _ μ _ hZ hU hword
    refine prime_word_limit e s hs j hj a ha hinj A hk μ hr H B ?_ b W f m hm ?_ hZ hU hword
    · filter_upwards [hscale] with n hn
      exact ⟨hn.1,hn.2.1,hn.2.2.1⟩
    filter_upwards [hscale, hu, hf] with n hn hu' hf'
    obtain ⟨_,_,_,_,_,_,hd,hp,hlog,_⟩ := hn
    refine Eventually.of_forall fun z => ⟨fun y _ =>
      primeOnly_le (T n) hp hd hlog (u n) hu' y, fun _ _ x => ?_,
      fun _ => 1, by simp, by simp, ?_⟩
    · simpa only [W, Complex.norm_real, Real.norm_eq_abs] using hf' z x
    · funext x
      exact (one_mul _).symm
  have hlim := hv.const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.expect_nonneg
    fun _ _ => norm_nonneg _) ?_ hlim
  filter_upwards [hscale] with n hn
  obtain ⟨hH,_,_,hsub,ht,hb,hd,_,_,hC⟩ := hn
  obtain ⟨c,hc,hc',he⟩ := prime_only_reweight (T n) (A (r n)) (B n) hsub ht hb hH hd hC
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun z _ => ?_
  let F (p x : 𝓞 K) := ∏ k ∈ s, W n z k (x + a k * p)
  have he' : (𝔼 p : ↥(T n), 𝔼 x : ↥(B n),
      primeWord s a (u n) (f n z) p.val x.val) = (c : ℂ) * V n z :=
    (prime_expect_eq (T n) (B n) (u n) F).trans (he (u n) F)
  rw [he', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_right hc' (norm_nonneg _)

end SarnakK
