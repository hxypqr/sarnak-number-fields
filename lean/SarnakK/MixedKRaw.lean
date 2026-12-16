module

public import SarnakK.MixedKAmplify
public import SarnakK.MixedKEdge

/-!
# Correcting raw polynomial comparisons before simultaneous lifting

The integer horizontal correction is allowed to depend on the vertex.
Constancy of the new horizontal edge polynomials is proved separately.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw MarkGraph TwoStep Flatten

variable {e : Coordinates K} {r b s : ℕ} {Z P S : Finset (𝓞 K)} {G : Arcs Z P}
  {A : Stage e r} {B H D T : ℝ}
  {Q : 𝓞 K → (Fin (Module.finrank ℚ K) → ℝ) → Fin r → ℝ}
  {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

def RawBook (A : Stage e r) (G : Arcs Z P) (s b : ℕ) (B : ℝ) : Prop :=
  ∀ a ∈ G, ∃ E R : (J → ℝ) → (Fin r → ℝ) × ℝ,
    Compares A.law.B
      (A.g a.1.1.val ∘ timeMul e a.1.2.val) (A.g a.2.1.val ∘ timeMul e a.2.2.val) E R ∧
    Small (A.window a.1.1.val a.1.2.val) B E ∧ IntegralPair s (amplify b ∘ R)

def rowStage (A : Stage e r) (b : ℕ) (Q : 𝓞 K → (J → ℝ) → Fin r → ℝ) :
    Stage e r where
  law := A.law
  h := A.h
  pos := A.pos
  d := A.d+A.d
  M := 1
  nonzero := one_ne_zero
  g := fun x u => shiftPoint A.law b (Q x u) (A.g x u)

theorem intFn_pull {f : (J → ℝ) → ℝ} (e : Coordinates K) (q : 𝓞 K)
    (h : IntFn s f) : IntFn s (fun t => f (timeMul e q t)) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨Horizontal.pull e q p,(Horizontal.pull_degree ..).trans hp,
    fun t => (he _).trans (Horizontal.pull_eval ..).symm⟩

theorem RawBook.correct (h : RawBook A G s b B) (hb : 0 < b)
    (hend : Ends G (fun x => x.val ∈ S))
    (hq : ∀ x ∈ S, ∀ i, IntFn s (fun t => Q x t i)) :
    RawBook (rowStage A b Q) G s 1 ((b:ℝ)^2*B) := by
  intro a ha
  obtain ⟨E,R,hcmp,hsmall,hR⟩ := h a ha
  let U := fun t => Q a.1.1.val (timeMul e a.1.2.val t)
  let V₀ := fun t => Q a.2.1.val (timeMul e a.2.2.val t)
  let R' := fun t =>
    mul A.law.B (mul A.law.B (V₀ t,0) (amplify b (R t))) (inverse (U t,0))
  refine ⟨amplify b ∘ E,R',fun t =>
    shiftPoint_compare A.law b (U t) (V₀ t) (hcmp t),amplify_small hb hsmall,?_⟩
  have hu (i : Fin r) : IntFn s (fun t => U t i) :=
    intFn_pull e _ (hq _ (hend a ha).1 i)
  have hv (i : Fin r) : IntFn s (fun t => V₀ t i) :=
    intFn_pull e _ (hq _ (hend a ha).2 i)
  rw [show amplify 1 ∘ R' = R' from funext (fun t => amplify_one _)]
  exact hR.shift A.law hu hv

def RowHeight (A : Stage e r) (S : Finset (𝓞 K)) (b : ℕ)
    (Q : 𝓞 K → (J → ℝ) → Fin r → ℝ) (D : ℝ) : Prop :=
  ∀ x ∈ S, ∀ i : Fin r, ∃ p : MvPolynomial J ℝ, p.totalDegree ≤ A.d ∧
    (∀ m, |p.coeff m| ≤ D) ∧ ∀ t,
      (b:ℝ)*(A.g x t).1 i - Q x t i = MvPolynomial.eval t p

theorem rowStage_model (hm : Model A S z H) (hD : 0 ≤ D)
    (hq : ∀ x ∈ S, ∀ i, IntFn A.d (fun t => Q x t i))
    (hh : RowHeight A S b Q D) :
    ∃ z' : 𝓞 K → MvPolynomial J ℝ, Model (rowStage A b Q) S z' D := by
  have hc (x : 𝓞 K) (hx : x ∈ S) :
      PolyFn (A.d+A.d) (fun t => ((rowStage A b Q).g x t).2) := by
    have hv (i : Fin r) : PolyFn A.d (fun t => (A.g x t).1 i) := by
      obtain ⟨p,hp,_,he⟩ := hm.horizontal x hx i
      exact ⟨p,hp,he⟩
    have hz : PolyFn A.d (fun t => (A.g x t).2) := ⟨z x,hm.central x hx⟩
    exact shifted_central A.law b (g:=A.g x) (P:=Q x) ⟨hv,hz⟩ (hq x hx)
  unfold PolyFn at hc
  choose! z' hd he using hc
  refine ⟨z',hD,fun x hx => ⟨hd x hx,he x hx⟩,?_⟩
  intro x hx i
  obtain ⟨p,hp,hp',h⟩ := hh x hx i
  refine ⟨p,hp.trans (Nat.le_add_right ..),hp',?_⟩
  intro t
  simp only [rowStage,shiftPoint_fst,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact h t

end SarnakK.PrimeTransfer.ArchPeriod
