module

public import SarnakK.MixedKGauge

/-!
# The exact skew term and the bound for a central difference

Subtracting two central identities removes the unbounded central
constant and the constant bilinear term. The term involving both
horizontal slopes and the displacement remains.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical
open SimLift TwoStep ColourMatrix

variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "D" => (ι → ℝ)
local notation "G" => ((Fin r → ℝ) × ℝ)

theorem central_identity (L : SkewLaw r) {x d c : U} {z y ζ : ℝ} {ε : G}
    (h : (x,z) = mul L.B (mul L.B ε (x-d,y)) (c,ζ)) :
    ε.1 = d-c ∧
    z-y = ε.2 + ζ + L.B c d + L.B x d + 2*L.B x (c-d) := by
  have hv : x = ε.1+(x-d)+c := congrArg Prod.fst h
  have he : ε.1 = d-c := by
    calc
      ε.1 = ε.1 + (x-d) + c - x + (d-c) := by abel
      _ = d-c := by rw [← hv,sub_self,zero_add]
  refine ⟨he,?_⟩
  have hc : z = ε.2 + y + L.B ε.1 (x-d) + ζ + L.B (ε.1+(x-d)) c :=
    congrArg Prod.snd h
  rw [hc,show ε.1+(x-d) = x-c by rw [he]; abel,he]
  simp only [map_sub,LinearMap.sub_apply,L.alt]
  rw [skew L.B L.alt x d,skew L.B L.alt x c]
  ring

def increment (L : SkewLaw r) (W : Fin r → D) (g : D → G) (v u : D) :=
  centre L W (u+v) (g (u+v)) - centre L W u (g u)

def Controlled (L : SkewLaw r) (W : Fin r → D) (g h : D → G)
    (Δ : D) (c : Fin r → ℤ) (ζ M : ℝ) (u : D) : Prop :=
  ‖(g u).1-action W u‖ ≤ M ∧ ‖(h (u-Δ)).1-action W (u-Δ)‖ ≤ M ∧
  ∃ E : G, ‖E‖ ≤ M ∧ g u = mul L.B (mul L.B E (h (u-Δ))) (column c,ζ)

variable {L : SkewLaw r} {W : Fin r → ι → ℝ}
  {g h : (ι → ℝ) → (Fin r → ℝ) × ℝ}
  {Δ u v : ι → ℝ} {c : Fin r → ℤ} {ζ M : ℝ}

theorem Controlled.identity (H : Controlled L W g h Δ c ζ M u) (hm : 0 ≤ M) :
    ‖defect W c Δ‖ ≤ cost L (cost L M) ∧
    ∃ e : ℝ, |e| ≤ cost L (cost L M) ∧
      centre L W u (g u) - centre L W (u-Δ) (h (u-Δ)) =
        e + ζ + L.B (column c) (action W Δ) + L.B (action W u) (action W Δ)
        + 2*L.B (action W u) (defect W c Δ) := by
  obtain ⟨hg,hh,E,he,he'⟩ := H
  obtain ⟨ε,hε,h'⟩ := adjust_comparison L W hm hg hh he he'
  rw [map_sub] at h'
  obtain ⟨hv,hz⟩ := central_identity L h'
  change ‖column c - action W Δ‖ ≤ _ ∧ _
  refine ⟨?_,ε.2,?_,hz⟩
  · rw [norm_sub_rev,← hv]
    exact (norm_fst_le _).trans hε
  rw [← Real.norm_eq_abs]
  exact (norm_snd_le _).trans hε

theorem increment_bound (h₀ : Controlled L W g h Δ c ζ M 0)
    (hv : Controlled L W g h Δ c ζ M v) (hm : 0 ≤ M) :
    |increment L W g v 0 - increment L W h v (-Δ) -
      L.B (action W v) (action W Δ) - 2*L.B (action W v) (defect W c Δ)| ≤
      2*cost L (cost L M) := by
  obtain ⟨_,e₀,h₀',hz⟩ := h₀.identity hm
  obtain ⟨_,e,hv',he⟩ := hv.identity hm
  simp only [zero_sub,map_zero,LinearMap.zero_apply,mul_zero,add_zero] at hz
  unfold increment
  rw [zero_add,show -Δ+v = v-Δ by abel]
  have hle := (abs_sub e e₀).trans (add_le_add hv' h₀')
  rw [← two_mul] at hle
  refine le_trans (le_of_eq (congrArg abs ?_)) hle
  linarith only [hz,he]

end SarnakK.MixedCentral
