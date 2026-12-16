module

public import SarnakK.RealizeKSkewPacking
public import SarnakK.RealizeKBohrGlobal

/-!
# A bounded family of tests enforces local symmetry

There are fewer than L local characters whose approximate common
kernel suffices to symmetrize the frequency pairing on the smaller
Bohr neighbourhood.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {S : Finset (AddChar G ℂ)}
  {ρ ε η : ℝ} {φ : G → AddChar G ℂ} {L M : ℕ}

theorem build_binary
    (fail : ∀ W : Finset G, W.card < L → (∀ w ∈ W, w ∈ bohr S ρ) →
      ∃ x ∈ bohr S ρ, (∀ w ∈ W, ‖skew φ x w - 1‖ ≤ ε/(2*L:ℝ)) ∧
        ∃ y ∈ bohr S ρ, ε < ‖skew φ x y - 1‖)
    (n : ℕ) (hn : n ≤ L) :
    ∃ u w : Fin n → G, (∀ i, u i ∈ bohr S ρ) ∧ (∀ i, w i ∈ bohr S ρ) ∧
      (∀ i, ε < ‖skew φ (u i) (w i) - 1‖) ∧
      ∀ i j, i < j → ‖skew φ (u j) (w i) - 1‖ ≤ ε/(2*L:ℝ) := by
  induction n with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u,w,hu,hw,hd,ht⟩ := ih (by omega)
    let W := Finset.univ.image w
    have hW : W.card < L :=
      lt_of_le_of_lt Finset.card_image_le (by simpa using (show n < L by omega))
    have hmem : ∀ a ∈ W, a ∈ bohr S ρ := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hw _
    obtain ⟨x,hx,hx',y,hy,hy'⟩ := fail W hW hmem
    refine ⟨Fin.snoc u x,Fin.snoc w y,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,hu,hx]
    · intro i
      cases i using Fin.lastCases <;> simp [hw,hy]
    · intro i
      cases i using Fin.lastCases <;> simp [hd,hy']
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last,Fin.snoc_castSucc]
        exact hx' _ (Finset.mem_image_of_mem w (Finset.mem_univ i))
      | cast j =>
        rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
        exact ht i j (by simpa using hij)

theorem binary_tests [Fintype G] (h : LocallyAdditive φ (bohr S (1/4)))
    (hs : SkewBound φ (bohr S (1/4)) η)
    (hη : 0 < η) (hε : 0 < ε) (hl : 0 < L) (hm : 0 < M)
    (hl' : ((2:ℝ)^L)⁻¹ < η/2) (hm' : 8 ≤ η * (M * ε)) (hr : 0 ≤ ρ)
    (hρ : (L:ℝ)*(M*ρ) ≤ 1/16) :
    ∃ W : Finset G, W.card < L ∧ (∀ w ∈ W, w ∈ bohr S ρ) ∧
      ∀ x ∈ bohr S ρ, (∀ w ∈ W, ‖skew φ x w - 1‖ ≤ ε/(2*L:ℝ)) →
        ∀ y ∈ bohr S ρ, ‖skew φ x y - 1‖ ≤ ε := by
  by_contra! fail
  obtain ⟨u,w,hu,hw,hh,ht⟩ := build_binary fail L le_rfl
  exact no_binary h hs hη hε hl hm hl' hm' hr hρ u w hu hw hh ht

theorem logarithmic_symmetry [Fintype G] (h : LocallyAdditive φ (bohr S (1/4)))
    (hs : SkewBound φ (bohr S (1/4)) η)
    (hη : 0 < η) (hε : 0 < ε) (hl : 0 < L) (hm : 0 < M)
    (hl' : ((2:ℝ)^L)⁻¹ < η/2) (hm' : 8 ≤ η * (M * ε)) (hr : 0 ≤ ρ)
    (hρ : (L:ℝ)*(M*ρ) ≤ 1/16) (ht : 8*ρ/wavePrice S.card + ρ ≤ ε/(2*L:ℝ)) :
    ∃ T : Finset (AddChar G ℂ), T.card ≤ S.card + L ∧ S ⊆ T ∧
      ∀ x ∈ bohr T ρ, ∀ y ∈ bohr T ρ, ‖φ x y - φ y x‖ ≤ ε := by
  obtain ⟨W,hW,_,hw⟩ := binary_tests h hs hη hε hl hm hl' hm' hr hρ
  obtain ⟨T,hT,hst,ht'⟩ := global_tests h W
  have hρ' : ρ ≤ 1/16 :=
    (le_mul_of_one_le_left hr (Nat.one_le_cast.mpr hm)).trans
      ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hl)).trans hρ)
  have hb : bohr T ρ ⊆ bohr S ρ := fun _ hx χ hχ => hx χ (hst hχ)
  refine ⟨T,hT.trans (Nat.add_le_add_left hW.le _),hst,fun x hx y hy => ?_⟩
  rw [← sub_phase_distance (AddChar.norm_apply _ _)]
  exact hw x (hb hx) (fun w h' => (ht' ρ hr (by linarith) x hx w h').trans ht) y (hb hy)

end SarnakK.Hecke.CoordinateInverse.Derivative
