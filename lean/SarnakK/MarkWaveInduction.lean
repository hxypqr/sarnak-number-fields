module

public import SarnakK.MarkWaveBudget

/-!
# Tower-bounded uniform kernel induction

The side length of the embedded cube can be chosen before the
factorization threshold is known. The ratio estimate implies the
required lower bound once the prime scale exceeds the product of
the ratio bound and the threshold.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.LiftProblem.KernelClass
open NumberField Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {i h u D B L b : ℕ}

theorem longer_window (hw : WindowScale e P i h u D B L)
    (hh : SideRange i h) (hi : D*b ≤ i) : WindowScale e P i h u D b L := by
  have h₁ : i < h := (Nat.lt_succ_self i).trans_le
    ((Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) _).trans
      (hh.2.elim And.left (fun h₀ => (Nat.le_mul_of_pos_left _ (by positivity)).trans h₀)))
  have h₂ : D*b < D*L := (hi.trans_lt h₁).trans_le hw.ratio
  exact { hw with large := (Nat.lt_of_mul_lt_mul_left h₂).le }

variable {A : BallSupply K} {C : KernelClass e}

theorem Descent.uniform (hd : C.Descent A) (r : ℕ)
    (v : ℕ → ℕ) (hv : TowerBound v) (hp : ∀ n, 0 < v n) :
    ∃ t : ℕ → ℕ, TowerBound t ∧ ∀ n i : ℕ, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ c : ℝ} {h : ℕ},
        A.Cell i ξ c P → SideRange i h →
        ∀ p : LiftProblem (cubeClasses e P (2^i*h)), C.holds p n (v n) → p.rank ≤ r →
          p.comparison (ratio K i) (v n:ℝ)⁻¹ := by
  induction r generalizing v with
  | zero =>
    obtain ⟨t,ht,hb⟩ := base_range e A hv hp
    refine ⟨t,ht,?_⟩
    intro n i hi P _ ξ c h H hh p hC hr
    exact (C.controlled hC).terminal (C.terminal hC (Nat.eq_zero_of_le_zero hr)) (hb n i hi H hh)
  | succ r ih =>
    obtain ⟨t,ht,hb⟩ := base_range e A hv hp
    obtain ⟨D,s,hD,hs,hw⟩ := window_scale e ((TowerBound.const 8).mul hv)
      (fun n => Nat.mul_pos (by decide) (hp n)) (TowerBound.const 1)
    obtain ⟨w,l,hw',hl,hf⟩ := hd v D hv hD hp
    obtain ⟨g,hg,hg'⟩ := ih _ (child_tower hv hw') (fun n => child_pos (hp n))
    refine ⟨_,((ht.maximum hs).maximum (hl.maximum (hD.mul hl))).maximum hg,?_⟩
    intro n i hi P _ ξ c h H hh p hC hr
    simp only [max_le_iff] at hi
    obtain ⟨⟨⟨hit,his⟩,hil,hiD⟩,hig⟩ := hi
    rcases Nat.eq_zero_or_pos p.rank with h₀|h₀
    · exact (C.controlled hC).terminal (C.terminal hC h₀) (hb n i hit H hh)
    obtain ⟨L,hL⟩ := hw n i his H hh
    obtain ⟨a⟩ := hf n i hil H hh (longer_window hL hh hiD) p hC h₀
    apply a.compare hC (hp n) hL
    intro q hq hq'
    exact hg' n i hig H hh q hq (by omega)

end SarnakK.PrimeTransfer.MarkWave.LiftProblem.KernelClass
