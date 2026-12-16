module

public import SarnakK.PlaneKSandersGood

/-!
# Simultaneous approximation on all translates of the original set
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

def smooth (A : Finset G) (f : G → ℝ) (x : G) : ℝ := 𝔼 a : A, f (x+a.val)

def sampleSum (b : Fin n → G) (f : G → ℝ) (x : G) : ℝ := ∑ i, f (x+b i)

theorem sample_error [Nonempty A] {f : G → ℝ} {a : Fin n → A} {b : Fin n → G}
    (ha : sampleCost t (fun a : A => fun y => f (y+a.val)) a ≤ 4*exp (n*t^2))
    (hb : ∀ i, b i = (a i).val) (ht : 0 ≤ t)
    (hk : (Fintype.card G:ℝ) ≤ 2^k * A.card) (x : G) :
    t * |smooth A (sampleSum b f) x - n * smooth A (smooth A f) x| ≤ k+2+n*t^2 := by
  have hi : Function.Injective (fun u : A => x+u.val) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  have hr := sample_restrict ha _ hi (k := k) (by rwa [Fintype.card_coe])
  let e (u : A) := deviation (fun z : A => f (x+u.val+z.val)) a
  have he (u : A) : e u = sampleSum b f (x+u.val) - n * smooth A f (x+u.val) := by
    simp only [e,deviation,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,sampleSum,hb,smooth]
  have h : |𝔼 u, e u| ≤ 𝔼 u, |e u| := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (Fintype.card A) : (0:ℝ) ≤ _)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)
  have hh := (mul_le_mul_of_nonneg_left h ht).trans hr
  conv at hh => lhs; rhs; arg 1; simp only [he]
  rw [Finset.expect_sub_distrib,← Finset.mul_expect] at hh
  exact hh

theorem translate_error [Nonempty A] {f : G → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hk : (Fintype.card G:ℝ) ≤ 2^k * A.card)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ 2^(k*n+1)*T.card ∧
      ∀ u ∈ T, ∀ x, t * |n * (smooth A (smooth A f) (x+u) - smooth A (smooth A f) x)| ≤
        2*(k+2+n*t^2) := by
  obtain ⟨B,hB,hb⟩ := many_good (F := fun a : A => fun y => f (y+a.val))
    (fun _ _ => hf _) hk (by rwa [abs_of_nonneg ht]) n
  obtain ⟨b,U,hU,hu⟩ := common_translates (fun u : G => fun _ : Fin n => u) hB
  have hu' : U.Nonempty := Finset.card_pos.mp (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hU
    exact (not_le.mpr (by positivity)) hU)
  obtain ⟨v,hv⟩ := hu'
  have he (u : G) (hu' : u ∈ U) (x : G) :
      t * |smooth A (sampleSum b f) (x+u) - n * smooth A (smooth A f) x| ≤ k+2+n*t^2 := by
    obtain ⟨a,ha,hc⟩ := hb _ (hu u hu')
    have hh := sample_error hc ha ht hk x
    have hs : smooth A (sampleSum (b + fun _ : Fin n => u) f) x =
        smooth A (sampleSum b f) (x+u) := by
      exact Finset.expect_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        congrArg f (by rw [Pi.add_apply]; abel)
    rwa [hs] at hh
  refine ⟨U.image (fun u => u-v),by rwa [Finset.card_image_of_injective _
    (fun _ _ h => sub_left_inj.mp h)],?_⟩
  intro z hz x
  obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hz
  have h₁ := he v hv (x+(u-v))
  rw [show x+(u-v)+v = x+u by abel] at h₁
  have h₂ := he u hu' x
  rw [mul_sub,abs_sub_comm]
  have h₃ := abs_sub_le ((n:ℝ)*smooth A (smooth A f) x)
    (smooth A (sampleSum b f) (x+u)) ((n:ℝ)*smooth A (smooth A f) (x+(u-v)))
  rw [abs_sub_comm (n * smooth A (smooth A f) x) (smooth A (sampleSum b f) (x+u))] at h₃
  linarith [mul_le_mul_of_nonneg_left h₃ ht]

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
