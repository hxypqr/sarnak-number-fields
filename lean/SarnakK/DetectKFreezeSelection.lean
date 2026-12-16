module

public import SarnakK.DetectKChop

/-! # A stationary vertical signal on a polynomial-size subcube -/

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

variable {N q : ℕ} {ψ : X.G → ℂ} {m : ℤ}

theorem box_mono {x : 𝓞 K} (hx : PositiveBox e N x) (hn : N ≤ L) : PositiveBox e L x :=
  fun i => ⟨(hx i).1,(hx i).2.trans (by exact_mod_cast hn)⟩

theorem site_path (hg : g ∈ X.paths) (a : 𝓞 K) (q : ℕ) : g ∘ Weyl.site a q ∈ X.paths := by
  apply (X.graded _).mpr
  intro i
  exact Weyl.site_span ((X.graded _).mp hg i) a q

def freezeCost (s : ℕ) := testCost s+3

theorem Stage.freeze (T : Stage A L B g) (h : Control A B) (hg : X.ExactGrid)
    (hs : CentralSignal A L g ψ m) (hL : B^chopCost dK s ≤ L) :
    ∃ q N : ℕ, 0 < q ∧ q ≤ B^periodCost s ∧ 0 < N ∧ q*N < L ∧
      L ≤ B^(chopCost dK s+1)*N ∧ ∃ a, PositiveBox e (L-q*N) a ∧
      Test A (B^freezeCost s) (T.frozen ψ a) m ∧
      ((B^freezeCost s:ℕ):ℝ)⁻¹ ≤ ‖cubeMean e N (T.frozen ψ a) (T.f ∘ Weyl.site a q)‖ := by
  obtain ⟨q,hq,hq',hw⟩ := T.variation h hg hs
  obtain ⟨N,hn,hb,hl,hd,ht⟩ := chop h.two hq' hL
  have hp := h.pos
  have hm : 0 < M := by exact_mod_cast (abs_pos.mpr hs.nonzero).trans_le hs.height
  let δ := (4*(B:ℝ))⁻¹
  have hδ : 2*(2*δ) ≤ ‖Weyl.mean e L (ψ ∘ g)‖ := by
    have he := hs.mean
    rw [← cube_average] at he
    have h' : 2*(2*δ) = (B:ℝ)⁻¹ := by unfold δ; field_simp; ring
    rw [h']
    exact (inv_anti₀ (by positivity) (Nat.cast_le.mpr h.height)).trans he
  obtain ⟨a,ha,hu⟩ := subcube e (ψ ∘ g) (fun _ => hs.unit _) hn hb hδ
    (hd.trans (by change δ ≤ 2*δ; unfold δ; linarith [show (0:ℝ) ≤ (4*(B:ℝ))⁻¹ by positivity]))
  have ha' := box_mono ha (Nat.sub_le L _)
  refine ⟨q,N,hq,hq',hn,hb,hl,a,ha,(T.frozen_test h hg hs ha').mono
    (Nat.pow_le_pow_right hp (Nat.le_add_right _ _)),?_⟩
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let f := (ψ ∘ g) ∘ Weyl.site a q
  let u := T.frozen ψ a ∘ (T.f ∘ Weyl.site a q)
  have hh : ‖Weyl.mean e N f - Weyl.mean e N u‖ ≤ δ := by
    rw [Weyl.mean,Weyl.mean,← Finset.expect_sub_distrib]
    apply Periodic.avg_norm
    intro z
    have hz := grid_box e z
    refine (hw a _ ha' (site_box ha hz hb.le) (site_congr _ _ _)).trans ?_
    refine le_trans ?_ ht
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by rw [Nat.cast_mul]; exact site_diff _ _ _ hz)
        (by positivity)) (by positivity)
  have he : δ ≤ ‖Weyl.mean e N u‖ := by
    have hv := norm_le_norm_sub_add (Weyl.mean e N f) (Weyl.mean e N u)
    change 2*δ ≤ ‖Weyl.mean e N f‖ at hu
    linarith
  have h₁ : 4*B ≤ B^freezeCost s := by
    have h₂ : 2 ≤ B := h.two
    exact (Nat.mul_le_mul_right B (by nlinarith : 4 ≤ B^2)).trans
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right hp (Nat.le_add_left _ _))
  rw [← cube_average]
  exact (inv_anti₀ (by positivity) (by exact_mod_cast h₁)).trans he

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
