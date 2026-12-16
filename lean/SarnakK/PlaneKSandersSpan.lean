module

public import SarnakK.PlaneKSandersRiesz

/-!
# Simultaneous approximate annihilation of the Riesz support
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

variable {S : Finset (AddChar G ℂ)} {ρ : ℝ} {χ ψ : AddChar G ℂ}

def Controlled (S : Finset (AddChar G ℂ)) (ρ : ℝ) (n : ℕ) (χ : AddChar G ℂ) : Prop :=
  ∀ x ∈ bohr S ρ, ‖χ x - 1‖ ≤ n*ρ

omit [Fintype G] in
theorem Controlled.mono (hc : Controlled S ρ n ψ) (hr : 0 ≤ ρ) (χ : AddChar G ℂ) :
    Controlled (Insert.insert χ S) ρ (n+1) ψ := by
  intro x hx
  refine (hc x (fun _ hy => hx _ (Finset.mem_insert_of_mem hy))).trans ?_
  rw [Nat.cast_succ,add_mul,one_mul]
  exact le_add_of_nonneg_right hr

theorem Controlled.sub (hc : Controlled S ρ n (ψ-χ)) :
    Controlled (Insert.insert χ S) ρ (n+1) ψ := by
  intro x hx
  have h := hc x (fun _ hy => hx _ (Finset.mem_insert_of_mem hy))
  have he := norm_mul_sub_one (AddChar.norm_apply (ψ-χ) x) (v := χ x)
  rw [← AddChar.add_apply,sub_add_cancel] at he
  rw [Nat.cast_succ,add_mul,one_mul]
  exact he.trans (add_le_add h (hx _ (Finset.mem_insert_self _ _)))

theorem Controlled.add (hc : Controlled S ρ n (ψ+χ)) :
    Controlled (Insert.insert χ S) ρ (n+1) ψ := by
  intro x hx
  have h := hc x (fun _ hy => hx _ (Finset.mem_insert_of_mem hy))
  have he := norm_mul_sub_one (AddChar.norm_apply (ψ+χ) x) (v := (-χ) x)
  rw [← AddChar.add_apply,add_neg_cancel_right] at he
  rw [Nat.cast_succ,add_mul,one_mul]
  exact he.trans (add_le_add h (show ‖(-χ) x - 1‖ ≤ ρ from
    bohr_neg hx _ (Finset.mem_insert_self χ S)))

theorem control_update (T : Finset G) {R : G → ℝ} (hr : 0 ≤ ρ)
    (hc : ∀ ψ, freq R ψ ≠ 0 → Controlled S ρ n ψ) (χ ψ : AddChar G ℂ)
    (hψ : freq (update R T χ) ψ ≠ 0) :
    Controlled (Insert.insert χ S) ρ (n+1) ψ := by
  by_cases h : freq R ψ = 0
  · by_cases hp : freq R (ψ+χ) = 0
    · refine (hc (ψ-χ) ?_).sub
      exact fun hm => hψ (by simp [freq_update,h,hp,hm])
    exact (hc _ hp).add
  exact (hc _ h).mono hr χ

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
