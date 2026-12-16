module

public import SarnakK.RowBridgeFamily
public import SarnakK.RowBridgeShrink
public import SarnakK.RowBridgeWindowPrice
public import SarnakK.RowBridgeChart
public import SarnakK.RowBridgeMake

/-!
# An entropy-row extension including all boundary hits
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

variable {G : RowGeometry e} {A : EntropyState e R U}
    {S : Type} [Fintype S] {I : S → Type}
    {p : (Σ s, I s) → Ideal (𝓞 K)} {z θ : ℝ}
    (s : BalancedWindow G A.toEntropyWindow)

set_option maxHeartbeats 4500000 in
theorem BalancedWindow.extend (hR : Tendsto R (U : Filter ℕ) atTop)
    (f : RowFamily e p z θ)
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hθ : 1 < θ) (hu : θ ≤ 2)
    (hL : 8 * (G.C + 3) ≤ (s.L : ℝ) * (θ - 1))
    (hsep : ∀ i, G.C * Fintype.card A.V < (Ideal.absNorm (p i) : ℝ)) :
    ∃ F : RowExtension A p (θ^(2+8*dK)), ∃ t : BalancedWindow G F.target,
      t.scale = s.scale*z ∧ t.r = s.r / θ ∧ t.L = shrinkSides s.L θ ∧
      (Fintype.card A.V : ℝ) * z ≤ θ^(3*dK) * Fintype.card F.target.V := by
  have hc : 0 ≤ G.C := (by norm_num : (0:ℝ) ≤ 2).trans G.large
  have ht : 0 < θ := zero_lt_one.trans hθ
  obtain ⟨u,hb⟩ := f.balance G s.shape.nonzero
  let g := (u : 𝓞 K) * f.centre
  let d := fun j => (u : 𝓞 K) * f.entry j
  have hg : g ≠ 0 := mul_ne_zero u.ne_zero f.nonzero
  have hd (j) : d j ≠ 0 := mul_ne_zero u.ne_zero (f.ne j)
  have hnear (j) : MultiplierControl e (d j) g θ := (f.nearby j).scale u
  obtain ⟨h₁,h₂,h₃⟩ := shrinkSides.bounds hc hθ hu hL
  obtain ⟨B,hB⟩ := make_window e hR (mul_ne_zero s.shape.nonzero hg)
    (div_pos s.shape.positive ht) (shrinkSides s.L θ)
  let t : BalancedWindow G B := ⟨s.a*g,s.r/θ,shrinkSides s.L θ,hB,hb⟩
  have he : t.scale = s.scale*z := f.cumulative u s.a
  have hi (j) : (timeMul e (d j)) ⁻¹' B.region ⊆ A.region := by
    rw [hB.region,s.shape.region]
    exact (hnear j).inside (hd j) ht.le (mul_div_cancel₀ _ ht.ne').le s.a
  have hs (j : ∀ s, I s) (a : S) (i : I a) (x y : B.V) :
      Ideal.absNorm (Ideal.span {B.site x - B.site y}) <
        (∏ k, Ideal.absNorm (p ⟨k,j k⟩)) * Ideal.absNorm (p ⟨a,i⟩) := by
    have hl := f.lower j
    rw [rowModulus_product p hp,map_prod] at hl
    exact s.separated t he h₁ hl (hsep ⟨a,i⟩) x y
  let F : RowExtension A p (θ^(2+8*dK)) := {
    target := B
    multiplier := d
    rows := fun j => Classical.choice (s.shape.cover hB (hd j) (f.corrected u j)
      (hnear j) ht.le hc s.inverse h₃)
    inside := hi
    separate := fun j a i _ => hs j a i
    size := fun j => s.loss t hR hθ.le he rfl h₂ (f.upper j) }
  exact ⟨F,t,he,rfl,rfl,s.site_counts t hθ.le he h₂⟩

end SarnakK.OrdinaryLaw
