module

public import SarnakK.DetectKLiftWeight

/-! # Transporting vertical characters to the square filtration -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {G : Type} [Group G] {C : Model G I} {S : Scheme C}
    {x y z : G} {a : I → ℤ} {w : I ⊕ I → ℤ} {f : ℕ → G}
    {D : Chart (S.V 1) (S.V 2) B H}

namespace Scheme
open scoped ComplexConjugate
variable {ψ : G → ℂ} {i : ℕ} {u : ℂ}

def translate (b : G) (ψ : G → ℂ) (x : G) := ψ (b*x)

theorem Observable.congr (h : S.Observable d c B ψ) (hy : y ∈ S.F.H 1)
    (hx : x*y⁻¹ ∈ S.F.H (d+1)) : ψ x = ψ y := by
  simpa only [inv_mul_cancel_right] using h.kernel _ hx _ hy

theorem Observable.swap (h : S.Observable d c B ψ) (hx : x ∈ S.F.H 1)
    (hy : y ∈ S.F.H d) (hz : z ∈ S.F.H 1) :
    ψ (x*y*z) = ψ (y*x*z) := by
  apply h.congr ((S.F.H _).mul_mem ((S.F.H _).mul_mem (S.start hy) hx) hz)
  rw [mul_inv_rev,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,← mul_assoc]
  have hh := S.F.comm hx hy
  rw [add_comm] at hh
  exact hh

theorem Observable.swap_left (h : S.Observable d c B ψ) (hx : x ∈ S.F.H 1)
    (hy : y ∈ S.F.H d) :
    ψ (x*y) = ψ (y*x) := by
  simpa using h.swap hx hy (S.F.H 1).one_mem

theorem Observable.translate_period (h : y ∈ S.periods ψ) (hx : x ∈ S.F.H 1) :
    y ∈ S.periods (translate x ψ) := by
  refine ⟨h.1,?_,h.2.2⟩
  intro z hz
  rw [translate,translate,← mul_assoc,h.2.1 _ ((S.F.H _).mul_mem hx hz)]

theorem Observable.shift (h : S.Observable d c B ψ) (hB : C.Bounds c B)
    (hx : x ∈ S.F.H 1) (hb : ‖C.log x‖ ≤ (B:ℝ)) :
    S.Observable d c (B^(c+1)) (translate x ψ) := by
  have h₂ := hB.two
  have hh : B ≤ B^(c+1) := Nat.le_self_pow (by omega) _
  refine ⟨fun y hy => h.unit _ ((S.F.H _).mul_mem hx hy),?_,?_,?_,?_⟩
  · intro y hy z hz
    by_cases hp : ‖C.log (y*z⁻¹)‖ ≤ 1
    · refine (h.lip _ ((S.F.H _).mul_mem hx hy) _ ((S.F.H _).mul_mem hx hz)).trans ?_
      rw [mul_inv_rev,← mul_assoc,mul_assoc x y,pow_succ',Nat.cast_mul,mul_assoc (B:ℝ)]
      exact mul_le_mul_of_nonneg_left (hB.conjugate le_rfl _ _ hb hp) (Nat.cast_nonneg _)
    have hl : (2:ℝ) ≤ (↑(B^(c+1)):ℝ) := by exact_mod_cast h₂.trans hh
    refine (norm_sub_le _ _).trans ((add_le_add (h.unit _ ((S.F.H _).mul_mem hx hy))
      (h.unit _ ((S.F.H _).mul_mem hx hz))).trans ?_)
    rw [one_add_one_eq_two]
    exact hl.trans (le_mul_of_one_le_right (by positivity) (le_of_not_ge hp))
  · intro y hy z hz
    have he := h.kernel _ (S.F.conj hx hy) _ ((S.F.H _).mul_mem hx hz)
    simpa only [translate,← mul_assoc,inv_mul_cancel_right] using he
  · obtain ⟨y,hy,w,hw,he⟩ := h.odd
    refine ⟨x⁻¹*y*x,by simpa using S.F.conj ((S.F.H _).inv_mem hx) hy,w,hw,?_⟩
    intro z hz
    simpa only [translate,← mul_assoc,mul_inv_cancel_left,mul_inv_cancel,one_mul] using
      he _ ((S.F.H _).mul_mem hx hz)
  intro P hp v hv hm
  obtain ⟨q,hq,hq',hq''⟩ := h.periodic (hh.trans hp) v hv hm
  exact ⟨q,hq,hq',translate_period hq'' hx⟩

def joint (b : G) (ψ : G → ℂ) (p : G × G) := ψ (b*p.1) * conj (ψ p.2)

theorem joint_diff {x y z w : ℂ} {R : ℝ}
    (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1) (ha : ‖x-y‖ ≤ R) (hb : ‖z-w‖ ≤ R) :
    ‖x * conj z - y * conj w‖ ≤ 2*R := by
  rw [show x*conj z-y*conj w = x*conj (z-w) + (x-y)*conj w by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hb)
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ha)

theorem Observable.square (h : S.Observable (d+1) c B ψ) (hB : C.Bounds c B)
    (hd : 0 < d) (hs : S.Strong (d+1) ψ) (hx : x ∈ S.F.H 1)
    (hb : ‖C.log x‖ ≤ (B:ℝ)) :
    S.square.Observable d (c*2) (2*B^(c+1)) (joint x ψ) := by
  have h' := h.shift hB hx hb
  have h₂ := hB.two
  have hh : B ≤ B^(c+1) := Nat.le_self_pow (by omega) _
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨y,z⟩ hy
    change ‖translate x ψ y*conj (ψ z)‖ ≤ 1
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (h'.unit y hy.1) (norm_nonneg _) (h.unit z hy.2.1)
  · rintro ⟨y,z⟩ hy ⟨v,w⟩ hv
    let R := ‖C.double.log ((y,z)*(v,w)⁻¹)‖
    obtain ⟨hy',hz'⟩ := (C.norm_double ((y,z)*(v,w)⁻¹) (norm_nonneg _)).mp le_rfl
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    apply joint_diff (h.unit w hv.2.1) (h'.unit y hy.1)
    · exact (h'.lip y hy.1 v hv.1).trans (mul_le_mul_of_nonneg_left hy' (by positivity))
    exact (h.lip z hy.2.1 w hv.2.1).trans (mul_le_mul (Nat.cast_le.mpr hh) hz'
      (norm_nonneg _) (by positivity))
  · rintro ⟨v,w⟩ hv ⟨y,z⟩ hy
    change (v,w) ∈ S.F.square.H (max (d+1) 1) at hv
    rw [max_eq_left (by omega)] at hv
    have hv' : v ∈ S.F.H (d+1) ∧ w ∈ S.F.H (d+1) ∧ v*w⁻¹ ∈ S.F.H (d+2) := hv
    have hy' : y ∈ S.F.H 1 := hy.1
    have hz' : z ∈ S.F.H 1 := hy.2.1
    obtain ⟨a,ha,he⟩ := hs.all w hv'.2.1
    have he' : ψ (x*(v*y)) = a*ψ (x*y) := by
      rw [← mul_assoc,h.swap hx hv'.1 hy',mul_assoc]
      have ht := (S.F.H _).mul_mem hx hy'
      rw [h.congr ((S.F.H _).mul_mem (S.start hv'.2.1) ht)
        (by rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]; exact hv'.2.2),he _ ht]
    change ψ (x*(v*y))*conj (ψ (w*z)) = ψ (x*y)*conj (ψ z)
    have heq : a*conj a = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]; norm_num
    rw [he',he _ hz',map_mul,show (a*ψ (x*y))*(conj a*conj (ψ z)) =
      (a*conj a)*(ψ (x*y)*conj (ψ z)) by ring,heq,one_mul]
  · obtain ⟨v,hv,a,ha,he⟩ := hs.odd
    refine ⟨(v,1),⟨S.start hv,(S.F.H 1).one_mem,?_⟩,a,ha,?_⟩
    · rw [inv_one,mul_one]
      exact S.F.down (by omega : 2 ≤ d+1) hv
    rintro ⟨y,z⟩ hy
    have hy' : y ∈ S.F.H 1 := hy.1
    change ψ (x*(v*y))*conj (ψ (1*z)) = a*(ψ (x*y)*conj (ψ z))
    rw [one_mul,← mul_assoc,h.swap hx hv hy',mul_assoc,he _ ((S.F.H _).mul_mem hx hy'),mul_assoc]
  intro P hp v hv hm
  have hl : B^(c+1) ≤ P := by omega
  have hm' : Short.row (v ∘ Sum.inl) ∈ S.V 1 := hm.1
  have hm'' : Short.row (v ∘ Sum.inr) ∈ S.V 1 := hm.2.1
  obtain ⟨q,hq,hq',hq''⟩ := h'.periodic hl _ (fun _ => hv _) hm'
  obtain ⟨m,hm₁,hm₂,hm₃⟩ := h.periodic (hh.trans hl) _ (fun _ => hv _) hm''
  refine ⟨q*m,Nat.mul_pos hq hm₁,by rw [pow_mul,pow_two]; exact Nat.mul_le_mul hq' hm₂,
    period_of_row hm ?_⟩
  rintro ⟨y,z⟩ hy
  have h₁ := (period_multiple hq'' (dvd_mul_right q m)).2.1 y hy.1
  have h₂ := (period_multiple hm₃ (dvd_mul_left m q)).2.1 z hy.2.1
  exact congrArg₂ (fun a b : ℂ => a * conj b) h₁ h₂

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
