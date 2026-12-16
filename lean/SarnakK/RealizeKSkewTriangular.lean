module

public import SarnakK.RealizeKSkewGeometric

/-!
# A polynomial bound on triangular witnesses to asymmetry

If successive witnesses vanish approximately on previous test
directions but have large diagonal values, the progression on the
test directions separates every pair. The skew bound forces the
length of this sequence to be small.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
  {S : Finset (AddChar G ℂ)} {ρ ε η : ℝ} {φ : G → AddChar G ℂ}
  {L M : ℕ}

theorem sub_phase_distance {a b : ℂ} (hb : ‖b‖ = 1) :
    ‖a * conj b - 1‖ = ‖a-b‖ := by
  have he : b * conj b = 1 := by rw [Complex.mul_conj',hb]; norm_num
  rw [show a*conj b - 1 = (a-b)*conj b by rw [sub_mul,he],norm_mul,Complex.norm_conj,hb,mul_one]

omit [Fintype G] in
theorem separated_rows {u w : Fin L → G}
    (hh : ∀ i, ε < ‖skew φ (u i) (w i) - 1‖)
    (ht : ∀ i j, i < j → ‖skew φ (u j) (w i) - 1‖ ≤ ε/2)
    {i j : Fin L} (hne : i ≠ j) :
    ∃ k, ε/2 ≤ ‖skew φ (u i) (w k) - skew φ (u j) (w k)‖ := by
  rcases lt_or_gt_of_ne hne with hij|hji
  · refine ⟨i,?_⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub (skew φ (u i) (w i)) (skew φ (u j) (w i)) 1,
      hh i,ht i j hij]
  refine ⟨j,?_⟩
  rw [norm_sub_rev]
  linarith [norm_sub_le_norm_sub_add_norm_sub (skew φ (u j) (w j)) (skew φ (u i) (w j)) 1,
    hh j,ht j i hji]

theorem no_triangular (h : LocallyAdditive φ (bohr S (1/4)))
    (hs : SkewBound φ (bohr S (1/4)) η)
    (hη : 0 < η) (hε : 0 < ε) (hl : 0 < L) (hm : 0 < M)
    (hl' : (L:ℝ)⁻¹ < η/2) (hm' : 8 ≤ η * (M * ε)) (hr : 0 ≤ ρ)
    (hρ : (L:ℝ)*(M*ρ) ≤ 1/16)
    (u w : Fin L → G) (hu : ∀ i, u i ∈ bohr S (1/16)) (hw : ∀ i, w i ∈ bohr S ρ)
    (hh : ∀ i, ε < ‖skew φ (u i) (w i) - 1‖)
    (ht : ∀ i j, i < j → ‖skew φ (u j) (w i) - 1‖ ≤ ε/2) : False := by
  let : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hl
  let : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hm
  let v (a : Fin L → Fin M) := ∑ i, (a i).val • w i
  have hv (a) : v a ∈ bohr S (1/16) :=
    bohr_mono (by simpa using hρ) (bohr_steps a hr hw)
  have hu' (i) := bohr_mono (show (1:ℝ)/16 ≤ 1/4 by norm_num) (hu i)
  have hd (i k) := bohr_mono (show (1:ℝ)/16 + 1/16 ≤ 1/4 by norm_num)
    (bohr_sub (hu i) (hu k))
  have hb := hs (Fin L) (Fin L → Fin M) u v hu'
    (fun a => bohr_mono (by norm_num) (hv a))
    (fun i a => bohr_mono (by norm_num) (bohr_add (hu i) (hv a))) hd
    (fun i a k b => bohr_mono (by norm_num)
      (bohr_sub (bohr_add (hu i) (hv a)) (bohr_add (hu k) (hv b))))
  have hp : (M:ℝ)*ρ ≤ 1/4 := by
    have := le_mul_of_one_le_left (by positivity : 0 ≤ (M:ℝ)*ρ) (Nat.one_le_cast.mpr hl)
    linarith
  have hsmall (i k : Fin L) (hik : i ≠ k) :
      ‖𝔼 a, skew φ (u i - u k) (v a)‖ ≤ η/2 := by
    obtain ⟨j,hj⟩ := separated_rows hh ht hik
    unfold v
    have he := h.skew_progression hr hw (u i - u k) hp (by rw [Fintype.card_fin]; linarith)
    rw [he]
    refine separated_product (fun _ => skew_norm _ _ _) hε hη hm hm' (i := j) ?_
    rw [h.skew_sub (hu' _) (hu' _) (hd _ _),sub_phase_distance (skew_norm _ _ _)]
    exact hj
  have hlarge (i k : Fin L) : ‖𝔼 a, skew φ (u i - u k) (v a)‖ ≤ 1 :=
    (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ => (skew_norm _ _ _).le)
  have he := hb.trans (average_off_diagonal hlarge hsmall (half_pos hη).le)
  rw [Fintype.card_fin] at he
  linarith

end SarnakK.Hecke.CoordinateInverse.Derivative
