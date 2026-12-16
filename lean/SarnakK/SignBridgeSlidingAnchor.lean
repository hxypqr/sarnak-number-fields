module

public import SarnakK.SignBridgeAnchorPower

/-!
# A single short line can test the energy of a full residue slice

When all translates of an anchor hit exactly the same fibre, the
average on that fibre can first average over the short line. Jensen's
inequality then removes the lattice sample from the right hand side.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]

variable {A C G : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup G]
    {B D : Finset A} {π : A →+ C} {ρ : A →+ G} {μ ν : Law G} {d : ℕ}

def Sliding (B : Finset A) (ρ : A →+ G) (π : A →+ C) (μ ν : Law G) (d : ℕ) : Prop :=
  Function.Injective μ.atIndex ∧ ∃ z : Fin d × C → G, Function.Injective z ∧
    ∀ a t, ∀ x ∈ B, (∃ i, z a + ν.atIndex t + μ.atIndex i = ρ x) ↔ π x = a.2

theorem Sliding.mono (h : Sliding B ρ π μ ν d) (hs : D ⊆ B) : Sliding D ρ π μ ν d := by
  obtain ⟨hm,z,hz,ha⟩ := h
  exact ⟨hm,z,hz,fun a t x hx => ha a t x (hs hx)⟩

theorem sliding_of_anchor (h : Anchored D ρ π μ d)
    (v : ν.Index → A) (hv : ∀ i, ρ (v i) = ν.atIndex i) (hπ : ∀ i, π (v i) = 0)
    (b : A) (hb : ∀ i, ∀ x ∈ B, x + b - v i ∈ D) :
    Sliding B ρ π μ ν d := by
  obtain ⟨hm,z,hz,ha⟩ := h
  let w (a : Fin d × C) := (a.1,a.2 + π b)
  have hw : Function.Injective w := by
    intro a b' he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    exact Prod.ext hx (add_right_cancel hy)
  refine ⟨hm,fun a => z (w a) - ρ b,fun _ _ he => hw (hz (sub_left_inj.mp he)),?_⟩
  intro a t x hx
  have he := ha (w a) _ (hb t x hx)
  rw [map_sub π,map_add π,hπ,sub_zero,show (w a).2 = a.2 + π b from rfl,add_left_inj] at he
  refine Iff.trans (exists_congr fun i => ?_) he
  rw [map_sub,map_add,hv]
  dsimp only
  constructor <;> intro h' <;> linear_combination (norm := abel) h'

omit [AddCommGroup G] in
theorem avg_norm_square (θ : Law G) (f : G → ℂ) :
    ‖θ.avg f‖^2 ≤ θ.avg fun x => ‖f x‖^2 := by
  have h : ‖θ.avg f‖ ≤ θ.avg (fun x => ‖f x‖) := by
    simp only [Law.avg,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans (θ.sq _)

variable [Fintype G]

theorem mixed_smear (μ ν : Law G) (f : G → ℂ) :
    mixed [μ] (fun x => ν.avg fun y => f (x+y)) ≤ mixed [ν] f := by
  rw [mixed_energy,mixed_energy]
  refine (Law.mono (uniform G) fun x => avg_norm_square μ (fun h => ν.avg
    fun k => f (x+h+k))).trans_eq ?_
  rw [Law.swap]
  refine (Law.congr μ (g := fun _ => (uniform G).avg
    fun x => ‖ν.avg fun k => f (x+k)‖^2) fun h => ?_).trans (μ.const _)
  exact uniform_shift (fun x => ‖ν.avg fun k => f (x+k)‖^2) h

variable [Fintype C]

theorem Sliding.lower (h : Sliding B ρ π μ ν d) (hB : PreservesDiff B ρ) (f : A → ℂ) :
    stepWeight μ d * restrictedCubeSum B [π.ker] f / Fintype.card G ≤
      mixed [ν] (extendZero B ρ f) := by
  obtain ⟨hm,z,hz,ha⟩ := h
  refine le_trans ?_ (mixed_smear μ ν _)
  rw [mixed_energy,uniform_avg,Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let F (x : G) := ‖μ.avg fun y => ν.avg fun t => extendZero B ρ f (x+y+t)‖^2
  have he (a : Fin d × C) :
      F (z a) = ‖∑ x ∈ fibre B π a.2, f x‖^2 / (Fintype.card μ.Index : ℝ)^2 := by
    have hu (t : ν.Index) : (μ.avg fun y => extendZero B ρ f (z a+y+ν.atIndex t)) =
        (∑ x ∈ fibre B π a.2, f x) / (Fintype.card μ.Index:ℂ) := by
      rw [Law.avg,Fintype.expect_eq_sum_div_card]
      simp only [add_right_comm (z a) _ (ν.atIndex t)]
      rw [anchor_sum hB hm _ _ (ha a t)]
    dsimp only [F]
    rw [Law.swap]
    change ‖𝔼 t : ν.Index, μ.avg fun y => extendZero B ρ f (z a+y+ν.atIndex t)‖^2 = _
    simp only [hu,Fintype.expect_const,norm_div,Complex.norm_natCast,div_pow]
  calc
    _ = ∑ a, F (z a) := by
      simp only [he,Fintype.sum_prod_type,← Finset.sum_div,restricted_energy,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,stepWeight]
      ring
    _ = ∑ x ∈ Finset.univ.image z, F x := (Finset.sum_image hz.injOn).symm
    _ ≤ ∑ x, F x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

end SarnakK.PrimeTransfer.MarkWave.Short
