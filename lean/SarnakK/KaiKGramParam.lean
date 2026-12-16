module

public import SarnakK.KaiKBalancedPair

/-!
# Canonical parameters for pairs of ideal generators

When (a)=IT, (b)=JT and m is the norm of T, each generator of ID
has the unique form au/m with (u)T=(m)D. A generator of JD then has
the form εbu/m for a unique unit ε.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "R" => 𝓞 K

def quot (m : ℕ) (x : R) := if h : (m:R) ∣ x then h.choose else 0

variable {I J T D : Ideal (𝓞 K)} {a b x y u v ε : 𝓞 K} {L : ℝ} {m : ℕ}

omit [NumberField K] in
theorem quot_mul (h : (m:R) ∣ x) : (m:R) * quot m x = x := by
  rw [quot,dite_eq_left h]
  exact h.choose_spec.symm

theorem quot_eq (hm : 0 < m) (h : x = (m:R)*y) : quot m x = y :=
  mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') ((quot_mul ⟨y,h⟩).trans h)

def common (T D : IdlK) (u : R) : Prop :=
  Ideal.span {u} * T = Ideal.span {(T.absNorm:R)} * D

theorem Balanced.parameter (ha : Balanced L I T a) (hx : x ≠ 0)
    (he : I*D = Ideal.span {x}) :
    ∃ u : R, u ≠ 0 ∧ common T D u ∧ a*u = (T.absNorm:R)*x := by
  have hi : x ∈ I := Ideal.dvd_span_singleton.mp ⟨D,he.symm⟩
  have hm : (T.absNorm:R)*x ∈ Ideal.span {a} := by
    rw [← ha.ideal,mul_comm (T.absNorm:R)]
    exact Ideal.mul_mem_mul hi (Ideal.absNorm_mem T)
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hm
  have hn := mul_ne_zero (Nat.cast_ne_zero.mpr ha.pos.ne') hx
  refine ⟨u,right_ne_zero_of_mul (hu ▸ hn : a*u ≠ 0),?_,hu.symm⟩
  unfold common
  apply mul_left_cancel₀ ha.ne_zero
  calc
    _ = (I*T) * Ideal.span {u} := by ac_rfl
    _ = Ideal.span {(T.absNorm:R)*x} := by
      rw [ha.ideal,Ideal.span_singleton_mul_span_singleton,← hu]
    _ = _ := by rw [← Ideal.span_singleton_mul_span_singleton,← he]; ac_rfl

theorem common.associated (hT : 0 < T.absNorm) (hu : common T D u)
    (hv : common T D v) : Associated u v :=
  Ideal.span_singleton_eq_span_singleton.mp
    (mul_right_cancel₀ (show T ≠ 0 from fun h => hT.ne' (Ideal.absNorm_eq_zero_iff.mpr h))
      (hu.trans hv.symm))

theorem common.smul (hu : common T D u) (hε : IsUnit ε) : common T D (ε*u) := by
  unfold common
  rw [← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr hε,
    ← Ideal.one_eq_top,one_mul]
  exact hu

theorem Balanced.reconstruct (ha : Balanced L I T a) (hn : u ≠ 0) (hu : common T D u) :
    (T.absNorm:R)*quot T.absNorm (a*u) = a*u ∧
      quot T.absNorm (a*u) ≠ 0 ∧ I*D = Ideal.span {quot T.absNorm (a*u)} := by
  have hp : Ideal.span {a*u} = Ideal.span {(T.absNorm:R)} * (I*D) := by
    rw [← Ideal.span_singleton_mul_span_singleton,← ha.ideal]
    calc
      _ = I * (Ideal.span {u} * T) := by ac_rfl
      _ = _ := by unfold common at hu; rw [hu]; ac_rfl
  have hd : Ideal.span {(T.absNorm:R)} ∣ Ideal.span {a*u} := ⟨_,hp⟩
  have hq := quot_mul (Ideal.mem_span_singleton.mp (Ideal.dvd_span_singleton.mp hd))
  have hm : Ideal.span {(T.absNorm:R)} ≠ (0:IdlK) := by
    rw [Ne,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr ha.pos.ne'
  refine ⟨hq,right_ne_zero_of_mul (hq.symm ▸ mul_ne_zero ha.nz hn),?_⟩
  apply mul_left_cancel₀ hm
  rw [Ideal.span_singleton_mul_span_singleton,hq,hp]

theorem Balanced.reconstruct_unit (hb : Balanced L J T b) (hn : u ≠ 0)
    (hu : common T D u) (hε : IsUnit ε) :
    (T.absNorm:R)*quot T.absNorm ((ε*b)*u) = (ε*b)*u ∧
      quot T.absNorm ((ε*b)*u) ≠ 0 ∧ J*D = Ideal.span {quot T.absNorm ((ε*b)*u)} := by
  rw [show ε*b*u = b*(ε*u) by ac_rfl]
  exact hb.reconstruct (mul_ne_zero hε.ne_zero hn) (hu.smul hε)

theorem shared_parameters (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : I*D = Ideal.span {x}) (hf : J*D = Ideal.span {y}) :
    ∃ ε u : R, IsUnit ε ∧ u ≠ 0 ∧ common T D u ∧
      a*u = (T.absNorm:R)*x ∧ (ε*b)*u = (T.absNorm:R)*y := by
  obtain ⟨u,hu,h₁,h₂⟩ := ha.parameter hx he
  obtain ⟨v,_,h₃,h₄⟩ := hb.parameter hy hf
  obtain ⟨δ,rfl⟩ := common.associated ha.pos h₁ h₃
  exact ⟨δ,u,δ.isUnit,hu,h₁,h₂,(by ac_rfl : (δ:R)*b*u = b*(u*δ)).trans h₄⟩

end SarnakK.PrimeClasses.Kai.Vaughan
