module

public import SarnakK.SignBridgeChain
public import SarnakK.SignBridgePhase
public import SarnakK.SignBridgeBoxes

/-!
# Harmonic descent for a class of disjoint boxes

The choice of phase can depend on the wave at the start of each box.
The same Gram estimate works for all of them. Discarded sites are
charged outside the descent and can be summed over all classes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField BigOperators

variable {K α : Type} [Field K] [NumberField K] [Fintype α]
    {e : Coordinates K} {H P k : ℕ} {T V A : Finset (𝓞 K)}
    {hH : 0 < H} {z : ModRing K H}
    {Z : GramBoxes e P k} {U : ∀ a, AuxiliaryBands α (2^Z.m a) T}
    {long : ℝ → Prop} {X B M δ ε c : ℝ} {m : ℕ}
local notation "Test" => (𝓞 K → ℂ)

def Program (Z : GramBoxes e P k) (U : ∀ a, AuxiliaryBands α (2^Z.m a) T)
    (X B : ℝ) (hH : 0 < H) (A : Finset (𝓞 K)) (z : ModRing K H)
    (V : Finset (𝓞 K)) (S : Set Test) (long : ℝ → Prop)
    (M δ ε c : ℝ) (m : ℕ) : Prop :=
  ∃ Ω F : Finset (𝓞 K), V ⊆ F ∧ F ⊆ Ω ∧ volume T F ≤ M ∧
  ∃ Y : Z.Placement T X B ↥Ω, ∀ i : α,
    ∀ a : ↥(alignedClass H A z) → ℂ, (∀ n, ‖a n‖ ≤ 1) →
      ∀ φ : 𝓞 K → Test, (∀ n, φ n ∈ S) →
      Chain Ω T F (initial (address e hH A z) V
        (rotated a (fun n x => φ n.val x.val))) long M δ ε c m
        (fun t => Y.families U t i)

def Selection (Z : GramBoxes e P k) (U : ∀ a, AuxiliaryBands α (2^Z.m a) T)
    (X B M ε c : ℝ) : Prop :=
  ∀ {β : Type} [Fintype β] (Y : Z.Placement T X B β) (x : EuclideanSpace ℝ β),
    ‖x‖^2 ≤ M → GramBounds Finset.univ (Y.families U) x ((ε/2)/c)

def InitialSize (e : Coordinates K) (H : ℕ) (A V : Finset (𝓞 K)) (M : ℝ) : Prop :=
  ∀ z : ModRing K H, ∀ n ∈ V,
    OrdinaryLaw.mass n ≤ M * Fintype.card (↥(alignedClass H A z) × ↥(cube e H))

set_option maxHeartbeats 1600000 in
theorem Program.bound {S : Set Test} (h : Program Z U X B hH A z V S long M δ ε c m)
    (hg : Selection Z U X B M ε c) (hb : Budget M δ ε m) (hc : 0 < c)
    (hl : ∀ v, long v → |v| ≤ ε) (hs : InitialSize e H A V M)
    (hn : (alignedClass H A z).Nonempty) (hS : ∀ φ ∈ S, ∀ j, ‖φ j‖ ≤ 1)
    (φ : 𝓞 K → Test) (hφ : ∀ n, φ n ∈ S) :
    (∑ n ∈ alignedClass H A z,
      (markedSignSum e T H n (φ n) - omitted e (H:=H) T V n)) ≤
        (alignedClass H A z).card * δ := by
  obtain ⟨Ω,F,hV,hF,hM,Y,hY⟩ := h
  let _ := hn.to_subtype
  let _ : Nonempty ↥(cube e H) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_cube]; exact pow_pos hH _)
  let ψ (n : ↥(alignedClass H A z)) (x : ↥(cube e H)) := φ n.val x.val
  have hψ (n x) : ‖ψ n x‖ ≤ 1 := hS _ (hφ _) _
  let χ := address e hH A z
  obtain ⟨a,ha,hr⟩ := rotate_initial χ T V (hV.trans hF) ψ hψ
  have he := energy_initial χ V _ hb.energy.le (rotated_le ha hψ) (fun i => hs z _)
  have hm := selected_bound hb hc ((initial_inWindow χ V _).enlarge (hV.trans hF)) he hl
    (hg Y _ ((vector_energy T hF).trans hM)) (fun i => hY i a ha φ hφ)
  have hmean : (𝔼 n : ↥(alignedClass H A z), (markedSignSum e T H n.val (φ n.val) -
      omitted e (H:=H) T V n.val)) ≤ δ := by
    rw [Finset.expect_sub_distrib,← outside_aligned e hH A z]
    apply sub_le_iff_le_add.mpr
    simp only [markedSignSum_subtype]
    exact hr.trans (add_le_add (hm.le.trans (by linarith only [hb.tolerance])) le_rfl)
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_coe_sort (alignedClass H A z)
    (fun n => markedSignSum e T H n (φ n) - omitted e (H:=H) T V n),Fintype.card_coe] at hmean
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hn))).mp hmean

theorem program_sum {S : Set Test} (h : ∀ z ∈ A.image (reduceMod K H),
      Program Z U X B hH A z V S long M δ ε c m)
    (hg : Selection Z U X B M ε c) (hb : Budget M δ ε m) (hc : 0 < c)
    (hl : ∀ v, long v → |v| ≤ ε) (hs : InitialSize e H A V M)
    (hS : ∀ φ ∈ S, ∀ j, ‖φ j‖ ≤ 1) (φ : 𝓞 K → Test) (hφ : ∀ n, φ n ∈ S) :
    (∑ n ∈ A, markedSignSum e T H n (φ n)) ≤
      A.card * δ + ∑ n ∈ A, omitted e (H:=H) T V n := by
  rw [← sub_le_iff_le_add,← Finset.sum_sub_distrib]
  refine sum_aligned_classes H A _ _ ?_
  intro z hz
  apply (h z hz).bound hg hb hc hl hs _ hS φ hφ
  obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hz
  exact ⟨n,Finset.mem_filter.mpr ⟨hn,he⟩⟩

end SarnakK.WeightedDescent.Harmonic
