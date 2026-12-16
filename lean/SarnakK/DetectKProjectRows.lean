module

public import SarnakK.DetectKGradedChart

/-! # Dual coordinates and integral pullback of quotient characters -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {V W : Submodule ℝ (I → ℝ)}
namespace Chart
variable (D : Chart V W B H)

theorem card (hr : Fintype.card I ≤ r) : Fintype.card D.S ≤ r := by
  rw [Fintype.card_coe]
  exact D.independent.card.trans ((Submodule.finrank_le _).trans (by simpa using hr))

theorem mem (v : D.S) : Short.row v.val ∈ V := by
  exact D.basis.le (frame_mem _ v.property)

def coeff (v : D.S) : (I → ℝ) →ₗ[ℝ] ℝ := (pairing (D.k v) v.val:ℝ)⁻¹ • form (D.k v)

theorem coeff_eq (v : D.S) (y : I → ℝ) :
    D.coeff v y = (pairing (D.k v) v.val:ℝ)⁻¹ * form (D.k v) y := rfl

theorem coeff_zero (v : D.S) {y : I → ℝ} (hy : y ∈ W) : D.coeff v y = 0 := by
  rw [D.coeff_eq,LinearMap.mem_ker.mp (D.ker v ((le_sup_left : W ≤ frameSpace W (D.S.erase v.val)) hy)),mul_zero]

theorem coeff_basis (v u : D.S) :
    D.coeff v (Short.row u.val) = if u = v then 1 else 0 := by
  rw [D.coeff_eq]
  split
  · subst u
    rw [← pairing_eq,inv_mul_cancel₀ (Int.cast_ne_zero.mpr (D.active v))]
  · rename_i h
    rw [LinearMap.mem_ker.mp (D.ker v (frame_mem _ (Finset.mem_erase.mpr
      ⟨fun h' => h (Subtype.ext h'),u.property⟩))),mul_zero]

def project (y : I → ℝ) := ∑ v : D.S, D.coeff v y • Short.row v.val

theorem decompose {y : I → ℝ} (hy : y ∈ V) : y - D.project y ∈ W := by
  have hh : y ∈ frameSpace W D.S := D.basis.symm ▸ hy
  obtain ⟨z,hz,t,ht,rfl⟩ := Submodule.mem_sup.mp hh
  clear hy hh
  have hh' : D.project t = t := by
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,hu,rfl⟩ := hx
      let u' : D.S := ⟨u,hu⟩
      change D.project (Short.row u'.val) = Short.row u'.val
      simp [project,D.coeff_basis,ite_smul]
    | zero => simp [project]
    | add a b _ _ ha hb =>
      simp only [project,map_add,add_smul,Finset.sum_add_distrib] at ha hb ⊢
      rw [ha,hb]
    | smul a b _ h =>
      simp only [project,map_smul,smul_eq_mul,mul_smul,← Finset.smul_sum] at h ⊢
      rw [h]
  have he : D.project (z+t) = D.project t := by
    simp only [project,map_add,D.coeff_zero _ hz,zero_add]
  rwa [he,hh',add_sub_cancel_right]

def leave (v : D.S) := ∏ u ∈ Finset.univ.erase v, pairing (D.k u) u.val
def mass := ∏ u : D.S, pairing (D.k u) u.val
def translate (l : D.S → ℤ) (i : I) := ∑ v : D.S, l v * D.leave v * D.k v i

theorem mass_ne : D.mass ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => D.active v

theorem translate_eq (l : D.S → ℤ) (y : I → ℝ) :
    form (D.translate l) y = D.mass * ∑ v, (l v:ℝ) * D.coeff v y := by
  change (∑ i, (D.translate l i:ℝ) * y i) = _
  simp only [translate,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have he : D.mass = pairing (D.k v) v.val * D.leave v :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm
  have hn : (pairing (D.k v) v.val:ℝ) ≠ 0 := Int.cast_ne_zero.mpr (D.active v)
  rw [he,Int.cast_mul,D.coeff_eq]
  change _ = _ * (_ * (_ * ∑ i, (D.k v i:ℝ)*y i))
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem translate_zero (l : D.S → ℤ) : W ≤ LinearMap.ker (form (D.translate l)) := by
  intro y hy
  rw [LinearMap.mem_ker,D.translate_eq]
  simp only [D.coeff_zero _ hy,mul_zero,Finset.sum_const_zero]

theorem translate_active {l : D.S → ℤ} (hl : l ≠ 0) :
    ¬V ≤ LinearMap.ker (form (D.translate l)) := by
  intro h
  apply hl
  funext u
  have hh := LinearMap.mem_ker.mp (h (D.mem u))
  simpa [D.translate_eq,D.coeff_basis,D.mass_ne] using hh

end Chart

end SarnakK.PrimeTransfer.MarkWave.OneParameter
