module

public import SarnakK.HeckeBridgeJets

/-!
# Rigidity of a small rational homogeneous term on the positive grid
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

theorem Supports.mono (hx : J.Supports j x) (hj : j ≤ k) : J.Supports k x :=
  fun _ hl => hx _ (hj.trans_lt hl)

theorem Supports.sub (hx : J.Supports j x) (hy : J.Supports j y) : J.Supports j (x-y) := by
  intro l hl a
  rw [map_sub,hx l hl,hy l hl,sub_zero]

theorem Supports.pred (hx : J.Supports (j+1) x) (h : ∀ a, J.coeff (j+1) a x = 0) :
    J.Supports j x := by
  intro l hl
  rcases (show j+1 ≤ l from hl).eq_or_lt with rfl|h'
  · exact h
  exact hx l h'

theorem Small.mono (hx : J.Small N W x) (hw : W ≤ V) : J.Small N V x :=
  fun j a t ht => (hx j a t ht).trans (Nat.cast_le.mpr hw)

theorem Small.neg (hx : J.Small N W x) : J.Small N W (-x) := by
  intro l a t ht
  simpa only [map_neg,Pi.neg_apply,abs_neg] using hx l a t ht

theorem Small.add (hx : J.Small N W x) (hy : J.Small N V y) : J.Small N (W+V) (x+y) := by
  intro l a t ht
  rw [map_add,Pi.add_apply,Nat.cast_add]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans
    (by rw [mul_add]; exact add_le_add (hx l a t ht) (hy l a t ht))

theorem Small.sub (hx : J.Small N W x) (hy : J.Small N V y) : J.Small N (W+V) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Rational.enlarge (hx : J.Rational q x) (h : q ∣ r) : J.Rational r x :=
  fun j a t => (hx j a t).enlarge h

theorem Rational.neg (hx : J.Rational q x) : J.Rational q (-x) := by
  intro j a t
  obtain ⟨m,hm⟩ := hx j a t
  exact ⟨-m,by rw [map_neg,Pi.neg_apply,mul_neg,hm,Int.cast_neg]⟩

theorem Rational.add (hx : J.Rational q x) (hy : J.Rational r y) : J.Rational (q*r) (x+y) := by
  intro j a t
  obtain ⟨m,hm⟩ := (hx j a t).enlarge (dvd_mul_right q r)
  obtain ⟨l,hl⟩ := (hy j a t).enlarge (dvd_mul_left r q)
  exact ⟨m+l,by rw [map_add,Pi.add_apply,mul_add,hm,hl,Int.cast_add]⟩

theorem Rational.sub (hx : J.Rational q x) (hy : J.Rational r y) : J.Rational (q*r) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem tiny {z : ℝ} (hz : Denom q z) (hq : 0 < q) (hj : 0 < j)
    (hs : (h:ℝ)^j * |z| ≤ W) (hh : q*W < h) : z = 0 := by
  have hh' : (q:ℝ)*W < (h:ℝ)^j := by
    exact_mod_cast hh.trans_le (Nat.le_self_pow hj.ne' _)
  have h₀ : 0 < (h:ℝ)^j := by
    have : 0 < h := by omega
    positivity
  have ha : (q:ℝ)*|z| < 1 := by
    apply lt_of_mul_lt_mul_left _ h₀.le
    rw [mul_left_comm,mul_one]
    exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_lt hh'
  obtain ⟨m,hm⟩ := hz
  rw [← abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),← abs_mul,hm,← Int.cast_abs] at ha
  have h : |m| < 1 := by exact_mod_cast ha
  have h' : m = 0 := by have := abs_lt.mp h; omega
  rw [h',Int.cast_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left (Nat.cast_ne_zero.mpr hq.ne')

theorem vanish (ha : J.Small h W a) (hz : J.Rational q z)
    (hq : 0 < q) (hh : q*W < h)
    (hx : J.Supports j (a+z)) :
    J.Supports j a ∧ J.Supports j z := by
  have hc (k) (hk : j < k) (b) : J.coeff k b a = 0 ∧ J.coeff k b z = 0 := by
    have he := hx k hk b
    rw [map_add] at he
    rcases le_or_gt k s with hl|hl
    · have h' : J.coeff k b a = J.coeff k b (0:A) := by
        refine samples_ext (J.form _ _ _) (J.form _ _ _) hl ?_
        intro t ht
        have ht' := congrFun he t
        simp only [Pi.add_apply,Pi.zero_apply] at ht'
        rw [map_zero,Pi.zero_apply]
        apply tiny _ hq ((Nat.zero_le j).trans_lt hk) (ha k b t ht) hh
        rw [eq_neg_of_add_eq_zero_left ht']
        simpa only [map_neg,Pi.neg_apply] using hz.neg k b t
      rw [map_zero] at h'
      exact ⟨h',by rwa [h',zero_add] at he⟩
    exact ⟨J.degree k hl b a,J.degree k hl b z⟩
  exact ⟨fun k hk b => (hc k hk b).1,fun k hk b => (hc k hk b).2⟩

variable {M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A}

theorem Action.supports (ha : J.Action P N h C M) (hx : J.Supports j x)
    (d : ↥P) (r : PrimeAlphabet P d) : J.Supports j (M d r x) := by
  intro k hk b
  funext t
  rw [ha.leading d r k x (hx.mono hk.le),hx k hk]
  rfl

end Jet
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
