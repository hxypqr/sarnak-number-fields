module

public import SarnakK.SignBridgeEntry
public import SarnakK.SignBridgeStart
public import SarnakK.SignBridgePassage

/-!
# From paired mesh routes to a whole centred estimate

The initial density adjustment is made after fixing the residue.
One choice of the four Gram families works for all residues, phase
choices and local waves.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke
open scoped BigOperators

variable {α : Type} [Fintype α]
    {e : Coordinates K} {H P k : ℕ} {T V A : Finset (𝓞 K)}
    {Z : GramBoxes e P k} {U : ∀ a, AuxiliaryBands α (2^Z.m a) T}
    {long : ℝ → Prop} {X B M δ ε c L Y C ρ b : ℝ} {m : ℕ}
    {S : Set (𝓞 K → ℂ)}

def Routes (Z : GramBoxes e P k) (U : ∀ a, AuxiliaryBands α (2^Z.m a) T)
    (X B : ℝ) (H : ℕ) (S : Set (𝓞 K → ℂ)) (L Y : ℝ) (long : ℝ → Prop)
    (M ε c : ℝ) (m : ℕ) : Prop :=
  ∃ Ω F : Finset (𝓞 K), cells e L Y H ⊆ F ∧ F ⊆ Ω ∧ volume T F ≤ M ∧
  ∃ W : Z.Placement T X B ↥Ω, ∀ i : α,
    ∃ R : Route Ω T F long M ε c m (fun t => W.families U t i),
      cutMesh e S (2*dK+2*dK) L Y H ⊆ R.D 0 ∧ openingCost e M ≤ R.a 0

set_option maxHeartbeats 1800000 in
theorem Routes.total {W : ℕ → Set (ℤ → ℂ)} {r : ℕ}
    (h : Routes Z U X B H S L Y long M ε c m)
    (hg : Selection Z U X B M ε c) (hb : Budget M δ ε m) (hc : 0 < c)
    (hl : ∀ v, long v → |v| ≤ ε)
    (G : AnnulusGrid e L Y H C ρ) (hL : 0 < L)
    (h0 : (0:𝓞 K) ∉ cells e L Y H)
    (hs : InitialSize e H A (cells e L Y H) M)
    (hw : ∀ n : 𝓞 K, (𝔼 i : ↥(cube e H), markAt T (n+i.val)) ≤ b)
    (hρ : 2*ρ*b ≤ δ/4)
    (hS : AffineStable S) (hsrc : realParts (sourceWaves K (W r)) ⊆ S)
    (hunit : ∀ φ ∈ pulledTests e W r, ∀ x, ‖φ x‖ ≤ 1)
    (φ : 𝓞 K → 𝓞 K → ℂ) (hφ : ∀ n, φ n ∈ pulledTests e W r) :
    (∑ n ∈ A, markedSignSum e T H n (padWord e P (φ n))) ≤
      A.card * δ + ∑ n ∈ A, omitted e (H:=H) T (annulus K L (H*Y)) n := by
  obtain ⟨Ω,F,hV,hF,hM,W',hW⟩ := h
  let V := annulus K L (H*Y)
  let p (n) := padWord e P (φ n)
  rw [← sub_le_iff_le_add,← Finset.sum_sub_distrib]
  refine sum_aligned_classes H A _ _ ?_
  intro z hz
  have hn : (alignedClass H A z).Nonempty := by
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hz
    exact ⟨n,Finset.mem_filter.mpr ⟨hn,he⟩⟩
  let _ := hn.to_subtype
  let _ : Nonempty ↥(cube e H) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_cube]; exact pow_pos G.side _)
  let ψ (n : ↥(alignedClass H A z)) (x : ↥(cube e H)) := p n.val x.val
  have hψ (n x) : ‖ψ n x‖ ≤ 1 := padWord_bounded e P (hunit _ (hφ _)) _
  let χ := address e G.side A z
  have hw' : (𝔼 i, markAt T (χ i)) ≤ b := by
    rw [average_rows]
    exact (Finset.expect_le_expect (fun i _ => hw i.val)).trans_eq (Fintype.expect_const _)
  have hd := G.error
  have ht (n) (hn : n ∈ cells e L Y H) := damping_bounds G hL hn
  obtain ⟨a,ha,hr⟩ := rotate_damp χ ψ hψ (cell_cover G) (hV.trans hF)
    (show 0 ≤ 2*ρ by positivity) (q := damping e H ρ)
    (fun n h => ⟨(ht n h).1.2,(ht n h).2⟩) hw'
  have he := energy_initial χ (cells e L Y H) _ hb.energy.le
    (damp_unit χ _ (damping e H ρ) _ (fun n h => (ht n h).1)
      (rotated_le (fun j => (ha j).le) hψ)) (fun i => hs z _)
  have ho := opening_cost G hS hb.energy hn h0 hs (k := 2*dK) (rotated a ψ)
    (fun j => padded_cut (P := P) hsrc ⟨φ j.val,hφ _,hunit _ (hφ _)⟩ (ha j))
  have hm := selected_bound hb hc ((initial_inWindow χ _ _).enlarge (hV.trans hF)) he hl
    (hg W' _ ((vector_energy T hF).trans hM)) (by
      intro i
      obtain ⟨R,hD,ha'⟩ := hW i
      exact R.chain hb.precision ((ho.mono hD).increase ha'))
  have hmean : (𝔼 n : ↥(alignedClass H A z), (markedSignSum e T H n.val (p n.val) -
      omitted e (H:=H) T V n.val)) ≤ δ := by
    rw [Finset.expect_sub_distrib,← outside_aligned e G.side A z]
    apply sub_le_iff_le_add.mpr
    simp only [markedSignSum_subtype]
    exact hr.trans (add_le_add ((add_le_add hm.le hρ).trans_eq (by ring)) le_rfl)
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_coe_sort (alignedClass H A z)
    (fun n => markedSignSum e T H n (p n) - omitted e (H:=H) T V n),Fintype.card_coe] at hmean
  rw [mul_comm _ δ]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hn))).mp hmean

end SarnakK.WeightedDescent.Harmonic
