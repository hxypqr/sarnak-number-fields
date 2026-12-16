module

public import SarnakK.HeckeBridgeJetRecurrence

/-!
# The finite constant-term list and rigidity of translations in degree zero
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

namespace Jet
variable {J : Jet e s A} {x y a z : A} {r V k : ℕ}

theorem eq_const (hx : J.Supports 0 x) (hy : J.Supports 0 y)
    (he : ∀ b, J.coeff 0 b x 0 = J.coeff 0 b y 0) : x = y := by
  apply sub_eq_zero.mp
  apply J.unique
  intro j b
  cases j with
  | zero =>
    funext t
    rw [map_sub,Pi.sub_apply,(J.form _ b x).constant,(J.form _ b y).constant,he,sub_self]
    rfl
  | succ j => exact (hx.sub hy) _ (Nat.succ_pos _) _

variable {M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A}

theorem Action.fixed (ha : J.Action P N h C M) (hx : J.Supports 0 x)
    (d : ↥P) (r : PrimeAlphabet P d) : M d r x = x := by
  apply eq_const (ha.supports hx d r) hx
  intro b
  rw [ha.leading d r 0 x hx,mul_zero]

theorem Supports.small_const (hx : J.Supports 0 x)
    (hs : J.Small h W x) : J.Small N W x := by
  intro j a t ht
  cases j with
  | zero => simpa using hs _ a t ht
  | succ j => simp [hx _ (Nat.succ_pos _)]

/-- A finite list over the fixed polynomial, with exact matching of
the local rational component. The smooth component is its complement. -/
structure Matches (J : Jet e s A) (M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A)
    (x : A) (N h W q Y : ℕ) where
  I : Type
  [finite : Fintype I]
  card : Fintype.card I ≤ Y
  right : I → A
  small : ∀ b, J.Small N Y (x - right b)
  rat : ∀ b, J.Rational Y.factorial (right b)
  cover : ∀ d r a z, J.Small h W a → J.Rational q z → M d r x = a + z →
    ∃ b, M d r (right b) = z

attribute [instance] Matches.finite

theorem fixed_list (ha : J.Action P N h C M) (hx : J.Supports 0 x)
    (hq : 0 < q) (hh : q*W < h) (hq' : q ≤ Y) (hw : W ≤ Y)
    (hy : (2*(q*W)+1)^Fintype.card (J.I 0) ≤ Y) :
    Nonempty (J.Matches M x N h W q Y) := by
  let I := {z : A // J.Supports 0 z ∧ J.Rational q z ∧ J.Small N W (x-z)}
  let f (i : I) (b : J.I 0) := q * J.coeff 0 b (x-i.val) 0
  let B := Finset.Icc (-(↑(q*W):ℤ)) (↑(q*W):ℤ)
  have hB : B.card = 2*(q*W)+1 := by unfold B; rw [Int.card_Icc]; omega
  have hmem (i : I) (b : J.I 0) : ⌊f i b⌋ ∈ B := by
    have h : |J.coeff 0 b (x-i.val) 0| ≤ W := by
      simpa only [pow_zero,one_mul] using i.property.2.2 _ b 0 (Or.inr (Or.inl rfl))
    have h' : |f i b| ≤ (↑(q*W):ℝ) := by
      rw [show f i b = _ from rfl,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    rw [abs_le] at h'
    apply Finset.mem_Icc.mpr
    refine ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg,Int.cast_natCast] using h'.1),?_⟩
    have hl := (Int.floor_le (f i b)).trans h'.2
    exact_mod_cast hl
  let code (i : I) (b : J.I 0) : ↥B := ⟨_,hmem i b⟩
  have inj : Function.Injective code := by
    intro i j he
    apply Subtype.ext
    apply eq_const i.property.1 j.property.1
    intro b
    have he' : ⌊f i b⌋ = ⌊f j b⌋ := congrArg Subtype.val (congrFun he b)
    have hi := i.property.2.1 0 b 0
    have hj := j.property.2.1 0 b 0
    obtain ⟨m,hm⟩ := hi
    obtain ⟨l,hl⟩ := hj
    simp only [f,map_sub,Pi.sub_apply,mul_sub,hm,hl,Int.floor_sub_intCast] at he'
    have hml : m = l := by omega
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne' : (q:ℝ) ≠ 0)
      (hm.trans (hml ▸ hl.symm))
  let _ := Fintype.ofInjective code inj
  refine ⟨⟨I,?_,fun i => i.val,fun i => i.property.2.2.mono hw,
    fun i => i.property.2.1.enlarge (Nat.dvd_factorial hq hq'),?_⟩⟩
  · refine (Fintype.card_le_of_injective code inj).trans ?_
    rwa [Fintype.card_fun,Fintype.card_coe,hB]
  intro d r a z hs hr he
  rw [ha.fixed hx] at he
  have hs' := hx
  rw [he] at hs'
  obtain ⟨ha',hz'⟩ := vanish hs hr hq hh hs'
  have h : J.Small N W (x-z) := by rw [he,add_sub_cancel_right]; exact ha'.small_const hs
  exact ⟨⟨z,hz',hr,h⟩,ha.fixed hz' d r⟩

end Jet
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
