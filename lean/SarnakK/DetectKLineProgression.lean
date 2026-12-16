module

public import SarnakK.DetectKLineRadius

/-! # Passing from many line obstructions to a single cube progression -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}

open AddCircle Vertical
open scoped ComplexConjugate

variable {M H W : ℕ} {ε : ℝ}

variable {D : ℕ} {g : 𝓞 K → ℝ}


variable {N R : ℕ} {x v : 𝓞 K}


theorem Split.progression (h : Split e d L B f) (hb : 2 ≤ B) (hl : 16*B*B ≤ L) :
    Progression e L (32*B*B) f := by
  obtain ⟨q,hq,hq',R,_,_,hr,hs⟩ := h
  let D := 16*B*B
  let N := L/D
  have hd : 0 < D := by unfold D; positivity
  have hp := hd.trans_le hl
  have hn : 0 < N := Nat.div_pos hl hd
  have hl' : D*N ≤ L := Nat.mul_div_le _ _
  have h₁ : L ≤ 32*B*B*N := by
    have ht : L < (N+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self N)
    exact ht.le.trans ((Nat.mul_le_mul_right _ (show N+1 ≤ 2*N by omega)).trans
      (by unfold D; exact le_of_eq (by ring)))
  have h₂ : q*N ≤ L := (Nat.mul_le_mul_right _ (hq'.trans (Nat.le_mul_of_pos_left B
    (by positivity : 0 < 16*B)))).trans hl'
  have h₃ : 16*(B:ℝ)*q*N ≤ L := by
    exact_mod_cast (Nat.mul_le_mul_right N (Nat.mul_le_mul_left (16*B) hq')).trans hl'
  have h₄ : (B:ℝ)*q*N/L ≤ 1/16 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h₅ : B ≤ 32*B*B := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨0,by simp,q,N,hq,hq'.trans h₅,hn,h₁,?_⟩
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have ha : ‖mean e N (wave (f ∘ site 0 q)) - wave f 0‖ ≤ 1/2 := by
    rw [mean,← Fintype.expect_const (ι := Fin dK → Fin N) (wave f 0),← Finset.expect_sub_distrib]
    apply Periodic.avg_norm
    intro z
    let t := e.symm (gridPoint z)
    obtain ⟨n,hn'⟩ := hr.period hq 0 t
    have he : f (site 0 q t) = 0+f 0+n+((f-R) (0+q • t)-(f-R) 0) := by
      rw [site,← hn',Pi.sub_apply,Pi.sub_apply]
      ring
    have h' := phase_diff he
    rw [AddCircle.coe_zero,show fourier 1 (0:𝕋) = 1 by simp [fourier_apply],one_mul] at h'
    have hw := hs.step hp (x := 0) (q := q) (by simp) (grid_norm e z) h₂
    refine h'.trans ?_
    unfold t
    linarith [hw.trans h₄]
  have hu := norm_le_norm_sub_add (wave f 0) (mean e N (wave (f ∘ site 0 q)))
  rw [norm_sub_rev,wave_norm] at hu
  have ht : (2:ℝ) ≤ ↑(32*B*B:ℕ) := by exact_mod_cast hb.trans h₅
  exact (inv_anti₀ (by positivity) ht).trans (by linarith)

theorem line_progression (e : Coordinates K) (d : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ M L R N : ℕ, 2 ≤ M → M^E ≤ L → M^E ≤ R → M^E ≤ N →
    L ≤ M*(N*R) → ∀ f : 𝓞 K → ℝ, (Terms.monomials e d).Spans f → Lines e d L R N M f →
      Progression e L (M^E) f := by
  obtain ⟨I,hI⟩ := line_recover e d
  obtain ⟨J,hJ⟩ := reconstruct e d
  have hc := Cost.param.pow I
  have hb := Cost.param.add hc
  have hd := Cost.param.add (hb.pow J)
  obtain ⟨E,hE⟩ := hc.add (((Cost.const 32).mul hd).mul hd)
  refine ⟨E+1,Nat.succ_pos _,?_⟩
  intro M L R N hM hL hR hN hlen f hf hh
  let B := M+M^I
  let D := M+B^J
  have he : M^I + 32*D*D ≤ M^(E+1) :=
    (hE M hM).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have hd : 2 ≤ D := hM.trans (Nat.le_add_right _ _)
  have hs : System e d L B 1 f := fun x hx j hj hj' =>
    (hI M L R N hM (by omega) (by omega) (by omega) hlen f hf hh x hx j hj hj').mono
      (Nat.le_add_left _ _) zero_le_one
  have ht := (hJ B L (hM.trans (Nat.le_add_right _ _)) (lt_of_lt_of_le (by positivity) hL)
    1 zero_le_one f hf hs).mono (Nat.le_add_left (B^J) M) zero_le_one
  have hu : Split e d L D f := by simpa only [Sharp,mul_one,D,Split] using ht
  exact (hu.progression hd ((show 16*D*D ≤ 32*D*D by gcongr; norm_num).trans (by omega))).mono (by positivity) (by omega)

end SarnakK.PrimeTransfer.MarkWave.Weyl
