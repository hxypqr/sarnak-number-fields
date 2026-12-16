module

public import SarnakK.RealizeKSkewBits

/-!
# A logarithmic rank bound for symmetry witnesses
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
  {S : Finset (AddChar G ℂ)} {ρ ε η : ℝ} {φ : G → AddChar G ℂ}
  {L M : ℕ}

theorem no_separated {I : Type} [Fintype I] [Nonempty I]
    (h : LocallyAdditive φ (bohr S (1/4)))
    (hs : SkewBound φ (bohr S (1/4)) η)
    (hη : 0 < η) (hε : 0 < ε) (hl : 0 < L) (hm : 0 < M)
    (hl' : (Fintype.card I:ℝ)⁻¹ < η/2) (hm' : 8 ≤ η * (M * ε)) (hr : 0 ≤ ρ)
    (hρ : (L:ℝ)*(M*ρ) ≤ 1/16)
    (u : I → G) (w : Fin L → G) (hu : ∀ i, u i ∈ bohr S (1/16)) (hw : ∀ i, w i ∈ bohr S ρ)
    (hsep : ∀ i j, i ≠ j → ∃ k, ε/2 ≤ ‖skew φ (u i) (w k) - skew φ (u j) (w k)‖) :
    False := by
  let : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hm
  let v (a : Fin L → Fin M) := ∑ i, (a i).val • w i
  have hv (a) : v a ∈ bohr S (1/16) :=
    bohr_mono (by simpa using hρ) (bohr_steps a hr hw)
  have hu' (i) := bohr_mono (show (1:ℝ)/16 ≤ 1/4 by norm_num) (hu i)
  have hd (i k) := bohr_mono (show (1:ℝ)/16 + 1/16 ≤ 1/4 by norm_num)
    (bohr_sub (hu i) (hu k))
  have hb := hs I (Fin L → Fin M) u v hu'
    (fun a => bohr_mono (by norm_num) (hv a))
    (fun i a => bohr_mono (by norm_num) (bohr_add (hu i) (hv a))) hd
    (fun i a k b => bohr_mono (by norm_num)
      (bohr_sub (bohr_add (hu i) (hv a)) (bohr_add (hu k) (hv b))))
  have hp : (M:ℝ)*ρ ≤ 1/4 := by
    have := le_mul_of_one_le_left (by positivity : 0 ≤ (M:ℝ)*ρ) (Nat.one_le_cast.mpr hl)
    linarith
  have hsmall (i k : I) (hik : i ≠ k) :
      ‖𝔼 a, skew φ (u i - u k) (v a)‖ ≤ η/2 := by
    obtain ⟨j,hj⟩ := hsep i k hik
    unfold v
    have hprod := h.skew_progression hr hw (u i - u k) hp (by rw [Fintype.card_fin]; linarith)
    rw [hprod]
    refine separated_product (fun _ => skew_norm _ _ _) hε hη hm hm' (i := j) ?_
    rw [h.skew_sub (hu' _) (hu' _) (hd _ _),sub_phase_distance (skew_norm _ _ _)]
    exact hj
  have hlarge (i k : I) : ‖𝔼 a, skew φ (u i - u k) (v a)‖ ≤ 1 :=
    (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ => (skew_norm _ _ _).le)
  have he := hb.trans (average_off_diagonal hlarge hsmall (half_pos hη).le)
  linarith


theorem no_binary (h : LocallyAdditive φ (bohr S (1/4)))
    (hs : SkewBound φ (bohr S (1/4)) η)
    (hη : 0 < η) (hε : 0 < ε) (hl : 0 < L) (hm : 0 < M)
    (hl' : ((2:ℝ)^L)⁻¹ < η/2) (hm' : 8 ≤ η * (M * ε)) (hr : 0 ≤ ρ)
    (hρ : (L:ℝ)*(M*ρ) ≤ 1/16)
    (u w : Fin L → G) (hu : ∀ i, u i ∈ bohr S ρ) (hw : ∀ i, w i ∈ bohr S ρ)
    (hh : ∀ i, ε < ‖skew φ (u i) (w i) - 1‖)
    (ht : ∀ i j, i < j → ‖skew φ (u j) (w i) - 1‖ ≤ ε/(2*L:ℝ)) : False := by
  let z (a : Fin L → Bool) (i : Fin L) := if a i then u i else 0
  have hz (a i) : z a i ∈ bohr S ρ := by
    unfold z
    split
    · exact hu _
    exact bohr_zero hr
  let v (a : Fin L → Bool) := ∑ i, z a i
  have hL : (L:ℝ)*ρ ≤ 1/16 :=
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hr (Nat.one_le_cast.mpr hm)) (Nat.cast_nonneg _)).trans hρ
  have hv (a) : v a ∈ bohr S (1/16) :=
    bohr_mono (by simpa using hL) (bohr_sum Finset.univ fun i _ => hz a i)
  refine no_separated h hs hη hε hl hm (by simpa using hl') hm' hr hρ v w hv hw ?_
  intro a b hab
  obtain ⟨k,hk,hle⟩ := first_bit hab
  let p (i : Fin L) := skew φ (u i) (w k)
  have hp (a) : skew φ (v a) (w k) = ∏ i, selectFactor p a i := by
    have hc : ((Finset.univ : Finset (Fin L)).card:ℝ)*ρ ≤ 1/4 := by
      rw [Finset.card_univ,Fintype.card_fin]
      linarith
    unfold v
    rw [skew_swap,h.skew_sum hr _ (hz a) _ _ hc,map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold selectFactor z
    split
    · exact (skew_swap _ _ _).symm
    rw [h.skew_zero (by norm_num),map_one]
  refine ⟨k,?_⟩
  rw [hp,hp]
  exact first_product (fun _ => skew_norm _ _ _) hε hk hle (hh k) (ht k)

end SarnakK.Hecke.CoordinateInverse.Derivative
