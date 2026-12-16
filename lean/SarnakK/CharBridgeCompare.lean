module

public import SarnakK.CharBridgeClass

/-!
# Comparing principal generators after extracting a common ideal

For integral ideals I and J prime to q, choose a nonzero x in I
coprime to q. If BI = (m) and BJ = (n), the relation x n = z m
gives an integral z coprime to q and (z) I = (x) J.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]
variable {B I J q : Ideal (𝓞 K)}

theorem choose_coprime {I q : Ideal (𝓞 K)} (hi : I ≠ ⊥) (hc : IsCoprime I q) :
    ∃ x : 𝓞 K, x ≠ 0 ∧ I ∣ Ideal.span {x} ∧ IsCoprime (Ideal.span {x}) q := by
  obtain ⟨x,hx,y,hy,h⟩ := Ideal.isCoprime_iff_exists.mp hc
  by_cases hn : x = 0
  · have hq : q = ⊤ := by
      rw [hn,zero_add] at h
      exact (Ideal.eq_top_iff_one _).mpr (h ▸ hy)
    have he : ∃ z ∈ I, z ≠ (0 : 𝓞 K) := by
      by_contra! h'
      exact hi (bot_unique (fun z hz => by simpa using h' z hz))
    obtain ⟨z,hz,hz'⟩ := he
    refine ⟨z,hz',Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hz),?_⟩
    rw [Ideal.isCoprime_iff_sup_eq,hq,sup_top_eq]
  exact ⟨x,hn,Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx),
    Ideal.isCoprime_iff_exists.mpr ⟨x,Ideal.subset_span (Set.mem_singleton x),y,hy,h⟩⟩

theorem compare_generators (hb : B ≠ ⊥) (hi : I ≠ ⊥) (hj : J ≠ ⊥)
    (hI : IsCoprime I q) (hJ : IsCoprime J q) {m n : 𝓞 K}
    (hm : B * I = Ideal.span {m}) (hn : B * J = Ideal.span {n}) :
    ∃ x z : 𝓞 K, x ≠ 0 ∧ z ≠ 0 ∧ IsCoprime (Ideal.span {x}) q ∧
      IsCoprime (Ideal.span {z}) q ∧ x * n = z * m ∧
      Ideal.span {x} * J = Ideal.span {z} * I := by
  obtain ⟨x,hx,hd,hc⟩ := choose_coprime hi hI
  have hdiv : Ideal.span {m} ∣ Ideal.span {x*n} := by
    rw [← hm,← Ideal.span_singleton_mul_span_singleton,← hn,mul_left_comm]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hd _)
  have hmem : x*n ∈ Ideal.span {m} :=
    (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdiv)
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hmem
  have he : Ideal.span {x} * J = Ideal.span {z} * I := by
    apply mul_left_cancel₀ (show B ≠ 0 from hb)
    rw [mul_left_comm,mul_left_comm B,hn,hm,Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton,hz,mul_comm m]
  have hn' : n ≠ 0 := fun ht => by
    rw [ht,Ideal.span_singleton_eq_bot.mpr rfl] at hn
    exact mul_ne_zero hb hj hn
  have hz' : z ≠ 0 := fun ht => by
    rw [ht,mul_zero] at hz
    exact mul_ne_zero hx hn' hz
  have hcp := hc.mul_left hJ
  rw [he] at hcp
  exact ⟨x,z,hx,hz',hc,hcp.of_mul_left_left,hz.trans (mul_comm _ _),he⟩

set_option maxHeartbeats 800000 in
theorem classOfIdeal_mul (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    classOfIdeal (I*J) = classOfIdeal I * classOfIdeal J := by
  rw [classOfIdeal,dite_eq_right (show I * J ≠ ⊥ from mul_ne_zero hi hj),
    classOfIdeal,dite_eq_right hi,classOfIdeal,dite_eq_right hj]
  let P : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  let Q : (Ideal (𝓞 K))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hj⟩
  exact map_mul ClassGroup.mk0 P Q

theorem classOfIdeal_iff (hi : I ≠ ⊥) :
    classOfIdeal I = 1 ↔ I.IsPrincipal := by
  rw [classOfIdeal,dite_eq_right hi]
  exact ClassGroup.mk0_eq_one_iff _

theorem classOfIdeal_eq_inv (hb : B ≠ ⊥) (hi : I ≠ ⊥) :
    classOfIdeal I = (classOfIdeal B)⁻¹ ↔ (B * I).IsPrincipal := by
  rw [← classOfIdeal_iff (mul_ne_zero hb hi),classOfIdeal_mul hb hi,
    mul_eq_one_iff_eq_inv']

end SarnakK.Hecke
