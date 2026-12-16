module

public import SarnakK.KaiKBalanced

/-!
# Simultaneous balanced representatives for ideal pairs

Fix the representative of the first ideal independently of the second.
Whenever both admit the same complementary factor making the product
principal, the second can be moved to the first cofactor by one of a
finite set of scalar ratios.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "dK" => Module.finrank ℚ K

def Matched (I J : IdlK) : Prop :=
  ∃ (D : IdlK) (x y : 𝓞 K), x ≠ 0 ∧ y ≠ 0 ∧ I*D = Ideal.span {x} ∧ J*D = Ideal.span {y}

def Shift (T U : IdlK) : Prop :=
  ∃ z w : 𝓞 K, z ≠ 0 ∧ w ≠ 0 ∧ T * Ideal.span {z} = U * Ideal.span {w}

variable {I J T U : Ideal (𝓞 K)} {a b z w : 𝓞 K} {L H : ℝ}

omit [NumberField K] in
theorem Matched.right (h : Matched I J) : J ≠ 0 := by
  obtain ⟨D,x,y,_,hy,_,he⟩ := h
  intro hj
  rw [hj,zero_mul,Ideal.zero_eq_bot] at he
  exact hy (Ideal.span_singleton_eq_bot.mp he.symm)

theorem Matched.shift (h : Matched I J) (ha : Balanced L I T a)
    (hb : Balanced L J U b) : Shift T U := by
  obtain ⟨D,x,y,hx,hy,he,hf⟩ := h
  refine ⟨x*b,y*a,mul_ne_zero hx hb.nz,mul_ne_zero hy ha.nz,?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
    ← he,← hf,← ha.ideal,← hb.ideal]
  ac_rfl

theorem shift_bound (K : Type) [Field K] [NumberField K] (X : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ T U : Ideal (𝓞 K), U ∈ window K X → T ∈ window K X → Shift T U →
      ∃ z w : 𝓞 K, z ≠ 0 ∧ w ≠ 0 ∧ T * Ideal.span {z} = U * Ideal.span {w} ∧
        ∀ φ : K →+* ℂ, ‖φ (w:K)‖ ≤ H * ‖φ (z:K)‖ := by
  let P := (window K X ×ˢ window K X).filter fun p => Shift p.1 p.2
  have hx (p : ↥P) : Shift p.val.1 p.val.2 := (Finset.mem_filter.mp p.property).2
  unfold Shift at hx
  choose z w hz hw he using hx
  let f := fun p : ↥P × (K →+* ℂ) => ‖p.2 (w p.1:K)‖ / ‖p.2 (z p.1:K)‖
  obtain ⟨H,hH⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 H,le_max_left _ _,fun T U hu ht hs => ?_⟩
  let p : ↥P := ⟨(T,U),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht,hu⟩,hs⟩⟩
  refine ⟨z p,w p,hz p,hw p,he p,fun φ => ?_⟩
  have hp : 0 < ‖φ (z p:K)‖ := norm_pos_iff.mpr
    ((map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (hz p)))
  exact (div_le_iff₀ hp).mp ((hH (Set.mem_range_self (p,φ))).trans (le_max_right _ _))

theorem span_move (hz : z ≠ 0) (hs : T * Ideal.span {z} = U * Ideal.span {w})
    (hb : J*U = Ideal.span {b}) :
    ∃ c : 𝓞 K, J*T = Ideal.span {c} ∧ z*c = b*w := by
  have ht : J*T * Ideal.span {z} = Ideal.span {b*w} := by
    rw [mul_assoc,hs,← mul_assoc,hb,Ideal.span_singleton_mul_span_singleton]
  have hd : Ideal.span {z} ∣ Ideal.span {b*w} := ⟨J*T,ht.symm.trans (mul_comm ..)⟩
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (Ideal.dvd_span_singleton.mp hd)
  refine ⟨c,?_,hc.symm⟩
  have hn : Ideal.span {z} ≠ (0:IdlK) := by
    rw [Ne,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
    exact hz
  apply mul_right_cancel₀ hn
  rw [ht,hc,Ideal.span_singleton_mul_span_singleton,mul_comm z]

theorem Balanced.move (hb : Balanced L J U b) (hl : 1 ≤ L)
    (ht : 0 < T.absNorm) (ht' : (T.absNorm:ℝ) ≤ L)
    (hH : 1 ≤ H) (hz : z ≠ 0) (hw : w ≠ 0)
    (hs : T * Ideal.span {z} = U * Ideal.span {w})
    (hr : ∀ φ : K →+* ℂ, ‖φ (w:K)‖ ≤ H * ‖φ (z:K)‖) :
    ∃ c, Balanced ((H*L)^dK) J T c := by
  obtain ⟨c,hc,he⟩ := span_move hz hs hb.ideal
  have h₀ : c ≠ 0 := right_ne_zero_of_mul (he.symm ▸ mul_ne_zero hb.nz hw)
  have hh := one_le_mul_of_one_le_of_one_le hH hl
  have hd : 0 < dK := Module.finrank_pos
  have hl' := le_self_pow₀ hh hd.ne'
  have hle := le_mul_of_one_le_left (zero_le_one.trans hl) hH
  have hu (φ : K →+* ℂ) : ‖φ (c:K)‖ ≤ H*L * idealRadius J := by
    have hp : 0 < ‖φ (z:K)‖ := norm_pos_iff.mpr
      ((map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hz))
    have hm : ‖φ (z:K)‖ * ‖φ (c:K)‖ = ‖φ (b:K)‖ * ‖φ (w:K)‖ := by
      rw [← norm_mul,← norm_mul,← map_mul,← map_mul]
      simp only [RingOfIntegers.coe_eq_algebraMap,← map_mul,he]
    apply le_of_mul_le_mul_left _ hp
    rw [hm]
    exact (mul_le_mul (hb.arch φ).2 (hr φ) (norm_nonneg _)
      ((norm_nonneg _).trans (hb.arch φ).2)).trans_eq (by ring)
  have hm : c ∈ J := Ideal.dvd_span_singleton.mp ⟨T,hc.symm⟩
  exact ⟨c,h₀,hc,ht,ht'.trans (hle.trans hl'),fun φ =>
    ⟨place_lower hb.ne_zero h₀ hm hh hu φ,
      (hu φ).trans (mul_le_mul_of_nonneg_right hl' (idealRadius_pos hb.ne_zero).le)⟩⟩

theorem balanced_pair (e : Coordinates K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ I : IdlK, I ≠ 0 →
      ∃ T a, Balanced L I T a ∧ ∀ J, Matched I J → ∃ b, Balanced L J T b := by
  obtain ⟨L,hl,h⟩ := exists_balanced e
  obtain ⟨H,hh,hs⟩ := shift_bound K ⌊L⌋₊
  have hp := zero_lt_one.trans_le hl
  have hd : 0 < dK := Module.finrank_pos
  have he := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hh hl) hd.ne'
  have hl' := (le_mul_of_one_le_left hp.le hh).trans he
  have hwin {D T : IdlK} {a : 𝓞 K} (ha : Balanced L D T a) : T ∈ window K ⌊L⌋₊ :=
    mem_window.mpr ⟨fun ht => ha.pos.ne' (Ideal.absNorm_eq_zero_iff.mpr ht),
      Nat.le_floor ha.bound⟩
  refine ⟨_,hl.trans hl',fun I hi => ?_⟩
  obtain ⟨T,a,ha⟩ := h I hi
  refine ⟨T,a,ha.mono hp hl',fun J hr => ?_⟩
  obtain ⟨U,b,hb⟩ := h J hr.right
  obtain ⟨z,w,hz,hw,hf,hg⟩ := hs T U (hwin hb) (hwin ha) (hr.shift ha hb)
  exact hb.move hl ha.pos ha.bound hh hz hw hf hg

end SarnakK.PrimeClasses.Kai.Vaughan
