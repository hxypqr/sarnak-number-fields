module

public import SarnakK.HeckeBridgePath

/-!
# Hitting a prescribed final scale

The backward construction allows the target t to depend on X. Its
only size requirement involving X is an explicit lower bound, to pay
for the initial side in the common grid radius. The terminal stage
is included in the complexity bound.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {a H m t D : ℕ} {u : ℕ → ℕ} {p : ℕ → JumpLimits} {N E T : ℕ → ℕ} {R X : ℝ}

theorem path_terminal (ht : 2^a ≤ t) (ha : 8 ≤ a) :
    t^8 ≤ 2^(16*Nat.log 2 t) ∧ 2^(16*Nat.log 2 t) ≤ (t+1)^19 ∧
    2^(16*Nat.log 2 t) ≤ 2^t ∧ 2^(16*Nat.log 2 t) ≤ t^16 ∧
    t^16 ≤ 2^16 * 2^(16*Nat.log 2 t) := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hl := Nat.pow_log_le_self 2 hp.ne'
  have hu := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) t).le
  obtain ⟨h₁,h₂,h₃⟩ := pathSide_bounds
    (ha.trans (Nat.le_log_of_pow_le (by decide) ht)) hl
    (hu.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · rw [mul_comm 16,pow_mul]
    exact Nat.pow_le_pow_left hl _
  refine (Nat.pow_le_pow_left hu _).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem JumpPath.schedule (s : JumpPath a (Nat.log 2 t) H m u)
    (ha : 8 ≤ a) (ht : 2^a ≤ t) (hD : D^7 ≤ t)
    (h₀ : E 0 ≤ 2^a) (hg : ∀ j, E (j+1) ≤ 2^(E j))
    (hN : ∀ k, N k ≤ E k ∧ (p k).width*5 ≤ E k)
    (hR : gridRadius K t ≤ R) (hX : (t:ℝ)^16*R ≤ X) :
    ∃ Y : ℝ, JumpSchedule K p N D m t H X (pathSide u) (pathGap u) Y ∧
      R ≤ Y ∧ (∀ k ≤ m, E k ≤ t) ∧ pathSide u m ≤ t^16 ∧ t^16 ≤ 2^16 * pathSide u m := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hr := (Real.exp_pos _).trans_le hR
  have hl := Nat.pow_log_le_self 2 hp.ne'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := path_terminal ht ha
  have hm : pathSide u m = 2^(16*Nat.log 2 t) := by rw [pathSide,s.finish]
  have hb : pathSide u 0 ≤ t^16 := by
    refine le_trans ?_ (hm.le.trans h₄)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (s.mono (Nat.zero_le m)))
  have hb₀ : 0 < (pathSide u 0:ℝ) := by unfold pathSide; positivity
  let Y := X / (pathSide u 0:ℝ)
  have hy : R ≤ Y := by
    refine (le_div_iff₀ hb₀).mpr ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hb : (pathSide u 0:ℝ) ≤ (t:ℝ)^16)
      hr.le).trans hX
  refine ⟨Y,⟨s.base,mul_div_cancel₀ _ hb₀.ne',hr.trans_le hy,fun j => ⟨_,rfl⟩,
      pathSide_next s.mono,?_,?_⟩,hy,?_,hm.le.trans h₄,by rwa [hm]⟩
  · intro k hk
    have hE := s.budget ha h₀ hg hk.le
    have hw := (s.room ha hk ((hN k).2.trans hE)).trans hl
    obtain ⟨hg₁,hg₂,_⟩ := s.gap ha hk
    obtain ⟨hu₁,hu₂,hu₃⟩ := pathSide_bounds
      (ha.trans (s.start.trans (s.mono (Nat.zero_le k)))) hg₁ hg₂
    exact ⟨((hN k).1.trans hE).trans hg₁,hu₁,hu₂,hu₃,hw,
      (gridRadius_mono K hw).trans (hR.trans hy)⟩
  · rw [hm]
    exact ⟨h₁,h₂,h₃,hD⟩
  intro k hk
  exact (s.budget ha h₀ hg hk).trans
    ((Nat.pow_le_pow_right (by decide) ((s.mono hk).trans s.finish.le)).trans hl)

def IterationBudget (p : ℕ → JumpLimits) (N T : ℕ → ℕ) : Prop :=
  ∃ E : ℕ → ℕ, (∀ k, E (k+1) ≤ 2^(E k)) ∧
    ∀ k, N k ≤ E k ∧ (p k).width*5 ≤ E k ∧ T k ≤ E k

theorem IterationBudget.target (budget : IterationBudget p N T)
    (K : Type) [Field K] [NumberField K] (D : ℕ) :
    ∃ H₀ t₀ : ℕ, ∀ H t : ℕ, H₀ ≤ H → t₀ ≤ t →
    ∀ R X : ℝ, gridRadius K t ≤ R → (t:ℝ)^16*R ≤ X →
    ∃ (m : ℕ) (h ℓ : ℕ → ℕ) (Y : ℝ), JumpSchedule K p N D m t H X h ℓ Y ∧
      R ≤ Y ∧ (∀ k ≤ m, T k ≤ t) ∧ h m ≤ t^16 ∧ t^16 ≤ 2^16 * h m := by
  obtain ⟨E,hg,hE⟩ := budget
  let a := 8 + E 0
  have ha : 8 ≤ a := Nat.le_add_right _ _
  have h₀ : E 0 ≤ 2^a := (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le
  refine ⟨2^(16*2^a),max (2^a) (D^7),?_⟩
  intro H t hH ht R X hR hX
  obtain ⟨ht',hd⟩ := max_le_iff.mp ht
  obtain ⟨m,u,s⟩ := jumpPath_exists hH _ (Nat.le_log_of_pow_le (by decide) ht')
  obtain ⟨Y,schedule,hy,hbudget,h₁,h₂⟩ := s.schedule (p := p) (N := N) ha ht' hd h₀ hg
    (fun k => ⟨(hE k).1,(hE k).2.1⟩) hR hX
  exact ⟨m,_,_,Y,schedule,hy,fun k hk => (hE k).2.2.trans (hbudget k hk),h₁,h₂⟩

end SarnakK.Hecke
