module

public import SarnakK.RaisingBridgeMixture
public import SarnakK.RaisingBridgeWrite

/-!
# Patching independent block approximants at a common cost

An atom of the global dictionary may specify a signed atom separately
on every block. Using a product law for those choices keeps the cost
of the patched expression at the single-block budget.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {X : Type} [Fintype X]

theorem product_marginal {I : X → Type} [∀ x, Fintype (I x)] (w : ∀ x, I x → ℝ)
    (h1 : ∀ x, ∑ i, w x i = 1) (x : X) (f : I x → ℂ) :
    (∑ i : ∀ x, I x, (∏ y, w y (i y)) • f (i x)) = ∑ j, w x j • f j := by
  let g : ∀ y, I y → ℂ := Function.update (fun _ _ => 1) x f
  have hp (i : ∀ y, I y) : (∏ y, g y (i y)) = f (i x) := by
    rw [Finset.prod_eq_single x]
    · simp [g]
    · intro y _ hy
      simp [g,hy]
    · simp
  have he := Fintype.prod_sum (fun y j => (w y j : ℂ) * g y j)
  rw [Finset.prod_eq_single x] at he
  · simp only [Finset.prod_mul_distrib,hp] at he
    simpa only [Complex.real_smul,Complex.ofReal_prod,g,Function.update_self] using he.symm
  · intro y _ hy
    simp only [g,Function.update_of_ne hy,mul_one,← Complex.ofReal_sum,h1,Complex.ofReal_one]
  · simp

variable {K : Type} [Field K] [NumberField K] {V : Type} [Fintype V]
    {p : X → ℝ} {s δ : ℝ} (G : HarmonicGrid K V p s δ)
    {U : X → Set (V → ℂ)} {Y : Set (𝓞 K → ℂ)}

def HarmonicGrid.atoms (U : X → Set (V → ℂ)) : Set (𝓞 K → ℂ) :=
  {A | ∃ a : X → V → ℂ, (∀ x, SignedAtom (U x) (a x)) ∧ G.write a = A}

theorem HarmonicGrid.patch_unit (hY : G.atoms U ⊆ Y)
    (M : ∀ x, WaveMixture (U x)) (hm : ∀ x, (M x).cost = 1) :
    WaveCost Y 1 (G.write (fun x => (M x).value)) := by
  let I (x : X) := (M x).index
  let _ : ∀ x, Fintype (I x) := fun x => (M x).finite
  let w (i : ∀ x, I x) := ∏ x, (M x).w (i x)
  let a (i : ∀ x, I x) := G.write (fun x => (M x).atom (i x))
  have hw (i : ∀ x, I x) : 0 ≤ w i := Finset.prod_nonneg fun x _ => (M x).nonneg (i x)
  have h1 : ∑ i, w i = 1 := by
    have he := Fintype.prod_sum (fun x j => (M x).w j)
    change (∏ x, (M x).cost) = ∑ i, w i at he
    simpa [hm] using he.symm
  have ha (i : ∀ x, I x) : WaveCost Y 1 (a i) :=
    .atom (hY ⟨_,fun x => (M x).signed (i x),rfl⟩)
  have he : (∑ i, w i • a i) = G.write (fun x => (M x).value) := by
    funext n
    rw [Finset.sum_apply]
    by_cases h : ∃ i : X × V, G.site i.1 i.2 = n
    · simp only [a,Pi.smul_apply,HarmonicGrid.write,dite_eq_left h,WaveMixture.value,
        Finset.sum_apply]
      exact product_marginal (fun x => (M x).w) hm h.choose.1
        (fun j => (M h.choose.1).atom j h.choose.2)
    simp [a,HarmonicGrid.write,h]
  have hc := WaveCost.weighted Finset.univ w a (fun i _ => hw i) (fun i _ => ha i)
  rw [h1,one_mul,he] at hc
  exact hc

theorem HarmonicGrid.patch (hY : G.atoms U ⊆ Y) {H : ℝ} (hH : 0 < H)
    (a : X → V → ℂ) (h : ∀ x, WaveCost (U x) H (a x)) :
    WaveCost Y H (G.write a) := by
  choose M hm hv using fun x => (h x).mixture
  let N (x : X) := (M x).scale (inv_pos.mpr hH).le
  have hn (x : X) : (N x).cost = 1 := by
    unfold N
    rw [WaveMixture.scale_cost,hm,inv_mul_cancel₀ hH.ne']
  have he : H • G.write (fun x => (N x).value) = G.write a := by
    funext n
    rw [Pi.smul_apply,HarmonicGrid.write,HarmonicGrid.write]
    split
    · unfold N
      rw [WaveMixture.scale_value,hv,Pi.smul_apply,← mul_smul,mul_inv_cancel₀ hH.ne',one_smul]
    simp
  have hc := (G.patch_unit hY N hn).scale H
  rw [abs_of_pos hH,mul_one,he] at hc
  exact hc

end SarnakK.PrimeTransfer
