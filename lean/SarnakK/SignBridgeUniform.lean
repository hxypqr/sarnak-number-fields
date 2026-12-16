module

public import SarnakK.SignBridgeLimits
public import SarnakK.SignBridgeEntries
public import SarnakK.SignBridgePacking
public import SarnakK.BallCodes

/-!
# All Gram entries for an actual prime supply

A fixed polynomial degree bounds the dictionary size. The test list,
window, auxiliary indices, and dyadic side at least the top scale can
then vary freely. No comparison of Gram entries remains as a hypothesis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1800000 in
theorem BallSupply.gram_entries (Q U : BallSupply K) (e : Coordinates K) (r k : ℕ)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, P ≤ 2^m →
    ∀ {α : Type} [Fintype α] (j : α → ℕ), Function.Injective j →
      (∀ i, bandIndex P ≤ j i ∧ j i ≤ r * bandIndex P) →
      (∀ i, realMass (U.T (2^j i)) ≤ 1) →
    ∀ {J : Type} [Fintype J] [Nonempty J] (S : Set (↥(cube e (2^m)) → ℝ))
      (D : J → ↥(cube e (2^m)) → ℂ), WordNet S D (wordMesh P) →
      (Fintype.card J : ℝ) ≤ (P:ℝ)^k →
    ∀ {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ}, RegularWindows A W →
      ∃ V : AuxiliaryBands α (2^m) (Q.T P),
        (∀ i, V.P i = U.T (2^j i)) ∧
        ∀ᶠ X in atTop, V.Entries e S (A X) (W X) B δ := by
  let d := δ / (2*B)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨c,hc,ht⟩ := top_caps e Q.T Q.inj Q.bounds
  obtain ⟨C,hC,hp⟩ := auxiliary_packing e r
  filter_upwards [ht,hp,auxiliary_range U.T U.lower U.inj U.bounds r,
    concentration_thresholds Q.lower r k hc hC hd,
    eventually_atTop.mpr Q.nonempty_tail] with P htP hpP huP hsP hne
  intro m hm α _ j hj hidx hv J _ _ S D hD hcard A W reg
  obtain ⟨V,he,hn,hg⟩ := huP (Q.T P)
    (fun y hy => ⟨(Q.bounds _ _ hy).1,(Q.bounds _ _ hy).2.1⟩) m j hj hidx
  obtain ⟨a,b,ha,ha',hb,hb',h₁,h₂,h₃,h₄⟩ := hsP
  let _ : ∀ y : ↥(Q.T P), Fintype (𝓞 K ⧸ Ideal.span ({y.val} : Set (𝓞 K))) := Q.single P
  have hJ := product_card hcard
  have htop := h₁.mono le_rfl hJ ha.le
  have haux (i : α) := h₂.mono (hn i) hJ hb.le
  have hv' (i : α) : V.V i ≤ 1 := by rw [AuxiliaryBands.V,he]; exact hv i
  have hγ : 0 ≤ auxiliaryCeiling (Module.finrank ℚ K) r P :=
    zero_le_one.trans (auxiliaryCeiling_one _ _ _)
  have h := V.entries e S reg (by positivity) (htP m hm) hγ hg (hpP hm V hg) hv'
    hD (wordMesh_nonneg P) hd ha ha' hb hb' htop.1 htop.2 h₃
    (fun i => (haux i).1) (fun i => (haux i).2) h₄ (B := B)
  have hcost : 2*d*B = δ := by unfold d; field_simp
  rw [hcost] at h
  exact ⟨V,he,h⟩

end SarnakK.Hecke
