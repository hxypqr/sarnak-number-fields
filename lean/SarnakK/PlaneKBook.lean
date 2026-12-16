module

public import SarnakK.PlaneKEnlarge

/-!
# The scalar comparison left after simultaneous lifting

With zero horizontal space all alternating terms vanish, and the
constant right factor does not affect any derivative.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw MvPolynomial

variable {Z P S : Finset (𝓞 K)} {G : Arcs Z P} {e : Coordinates K}
    {A : Stage e 0} {W : EdgeBook e 0 Z P} {H B : ℝ}
    {U : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

theorem scalar_book_error (hm : Model A S U H) (hb : LocalBook W.constantRight A G B)
    {a : (↥Z × ↥P) × (↥Z × ↥P)} (ha : a ∈ G)
    (hx : a.1.1.val ∈ S) (hy : a.2.1.val ∈ S) :
    ∃ (R : MvPolynomial J ℝ) (c : ℝ), R.totalDegree ≤ A.d ∧
      (∀ t, eval t R = eval (timeMul e a.1.2.val t) (U a.1.1.val) -
        eval (timeMul e a.2.2.val t) (U a.2.1.val) - c) ∧
      ∀ t, ‖timeMul e a.1.2.val t-rawTime e a.1.1.val‖ ≤ A.h → |eval t R| ≤ B := by
  obtain ⟨hd,h₁⟩ := hm.central _ hx
  obtain ⟨hd',h₂⟩ := hm.central _ hy
  let c : ℝ := (Int.castRingHom ℝ) ((W.D a).coeff 0)
  let R := realPull e a.1.2.val (U a.1.1.val) - realPull e a.2.2.val (U a.2.1.val) - C c
  have he (t : J → ℝ) : eval t R = eval (timeMul e a.1.2.val t) (U a.1.1.val) -
      eval (timeMul e a.2.2.val t) (U a.2.1.val) - c := by
    simp only [R,map_sub,eval_C,realPull_eval]
  refine ⟨R,c,(totalDegree_sub_C_le ..).trans ((totalDegree_sub ..).trans
    (max_le ((realPull_degree ..).trans hd) ((realPull_degree ..).trans hd'))),he,?_⟩
  intro t ht
  have hz (x y : Fin 0 → ℝ) : A.law.B x y = 0 := by
    rw [Subsingleton.elim x y,A.law.alt]
  have hh := congrArg Prod.snd (hb.compare _ ha t)
  simp only [Function.comp_apply,EdgeBook.constantRight,TwoStep.mul,TwoStep.right,
    intEval,eval₂Hom_C,hz,add_zero,h₁,h₂] at hh
  rw [he,hh]
  convert (hb.small _ ha t ht).2 using 2
  simp only [c,EdgeBook.constantRight]
  ring

end SarnakK.PrimeTransfer.ArchPeriod
