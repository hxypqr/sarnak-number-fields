module

public import SarnakK.DetectKInterior

/-! # Passing to a full affine subcube with prescribed spacing -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


open Central
local notation "dK" => Module.finrank ℚ K
variable {q N : ℕ}

private theorem ratio_gap {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    1-x^n ≤ n*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hx hx' (n := n)) (sub_nonneg.mpr hx')
    linarith

theorem cube_gap (ℓ : ℕ) {b : ℕ} (hb : b < L) :
    ((Fintype.card (Fin ℓ → Fin L):ℝ)-Fintype.card (Fin ℓ → Fin (L-b)))/
      Fintype.card (Fin ℓ → Fin L) ≤ (ℓ:ℝ)*(b/L) := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_pow,sub_div,div_self (by positivity),← div_pow]
  have hh := ratio_gap (x := ((L-b:ℕ):ℝ)/L) (by positivity)
    ((div_le_one hl).mpr (by exact_mod_cast Nat.sub_le _ _)) ℓ
  have he : 1 - ((L-b:ℕ):ℝ)/L = (b:ℝ)/L := by
    rw [Nat.cast_sub hb.le,sub_div,div_self hl.ne']
    ring
  rwa [he] at hh

def embed (hb : q*N < L) (z : Fin d → Fin N) :
    (Fin d → Fin (L-q*N)) ↪ (Fin d → Fin L) where
  toFun w i := ⟨(w i).val + q*(1+(z i).val),by
    have := Nat.mul_le_mul_left q (show 1+(z i).val ≤ N by omega)
    omega⟩
  inj' := by
    intro u v he
    funext i
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun he i)))

theorem embed_site (e : Coordinates K) (hb : q*N < L) (z : Fin dK → Fin N)
    (w : Fin dK → Fin (L-q*N)) :
    e.symm (gridPoint (embed hb z w)) =
      Weyl.site (e.symm (gridPoint w)) q (e.symm (gridPoint z)) := by
  apply e.injective
  rw [e.apply_symm_apply,Weyl.site,map_add,map_nsmul,e.apply_symm_apply,e.apply_symm_apply]
  funext i
  rw [Pi.add_apply,Pi.smul_apply]
  simp only [gridPoint,embed,Function.Embedding.coeFn_mk,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_assoc]

theorem grid_box (e : Coordinates K) (z : Fin dK → Fin L) :
    PositiveBox e L (e.symm (gridPoint z)) := by
  intro i
  rw [e.apply_symm_apply]
  unfold gridPoint
  exact ⟨by positivity,by omega⟩

theorem subcube (e : Coordinates K) (f : 𝓞 K → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hn : 0 < N) (hb : q*N < L) {δ : ℝ}
    (hm : 2*δ ≤ ‖Weyl.mean e L f‖) (hδ : (dK:ℝ)*((q*N:ℕ)/L) ≤ δ) :
    ∃ a, PositiveBox e (L-q*N) a ∧ δ ≤ ‖Weyl.mean e N (f ∘ Weyl.site a q)‖ := by
  let _ : Nonempty (Fin L) := ⟨⟨0,by omega⟩⟩
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let _ : Nonempty (Fin (L-q*N)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨w,hw⟩ := interior_witness (fun z : Fin dK → Fin L => f (e.symm (gridPoint z)))
    (fun _ => hf _) (embed hb) hm ((cube_gap _ hb).trans hδ)
  refine ⟨_,grid_box e w,?_⟩
  simpa only [embed_site,Weyl.mean,Function.comp_apply] using hw

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
