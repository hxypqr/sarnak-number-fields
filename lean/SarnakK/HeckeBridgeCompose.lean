module

public import SarnakK.HeckeBridgeTerms
public import SarnakK.HeckeBridgeChart

/-!
# Uniform substitution of finite families of integer terms

The output family depends on the formal polynomial and the input
terms. It is independent of all real coefficients chosen later.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Malcev
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K}
variable {I J : Type}

namespace Terms

theorem common (P : I → Terms e) (s : Finset I) :
    ∃ Q : Terms e, ∀ i ∈ s, ∀ f, (P i).Spans f → Q.Spans f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨constant e,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨(P i).join Q,?_⟩
    intro j hj f hf
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hf.left _
    exact (hQ _ h _ hf).right _

theorem compose (P : Terms e) (p : MvPolynomial I ℝ) :
    ∃ Q : Terms e, ∀ z : 𝓞 K → I → ℝ, (∀ i, P.Spans (fun x => z x i)) →
      Q.Spans (fun x => MvPolynomial.eval (z x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨constant e,fun _ _ => by simpa using spans_const e a⟩
  | add p q hp hq =>
    obtain ⟨R,hR⟩ := hp
    obtain ⟨T,hT⟩ := hq
    refine ⟨R.join T,fun z hz => ?_⟩
    simpa only [map_add] using (hR z hz).add (hT z hz)
  | mul_X p i hp =>
    obtain ⟨R,hR⟩ := hp
    refine ⟨R.product P,fun z hz => ?_⟩
    simpa only [map_mul,MvPolynomial.eval_X] using (hR z hz).mul (hz i)

theorem coordinate_terms [Fintype J] (P : Terms e) (p : J → MvPolynomial I ℝ) :
    ∃ Q : Terms e, ∀ z : 𝓞 K → I → ℝ, (∀ i, P.Spans (fun x => z x i)) →
      ∀ j, Q.Spans (fun x => coords p (z x) j) := by
  choose R hR using fun j => P.compose (p j)
  obtain ⟨Q,hQ⟩ := common R Finset.univ
  exact ⟨Q,fun z hz j => hQ j (Finset.mem_univ _) _ (hR j z hz)⟩

end Terms

variable {r : ℕ}

def InTerms (P : Terms e) (x : 𝓞 K → Space r) : Prop :=
  ∀ i, P.Spans (fun v => x v i)

def ReducedBefore (P : Terms e) (n : ℕ) (x : 𝓞 K → Space r) : Prop :=
  ∀ i : Fin r, i.val < n → P.Reduced (fun v => x v i)

theorem Chart.shift_terms (A : Chart r) (P : Terms e) (i : Fin r) :
    ∃ Q : Terms e, ∀ x : 𝓞 K → Space r, InTerms P x →
      ∀ m : 𝓞 K → ℤ, P.Spans (fun v => (m v:ℝ)) →
      InTerms Q (fun v => A.shift i (x v) (m v)) := by
  obtain ⟨Q,hQ⟩ := P.coordinate_terms (A.right i)
  refine ⟨Q,?_⟩
  intro x hx m hm
  exact hQ (fun v => withParameter (x v) (m v)) (by
    rintro (_|j)
    · exact hm
    exact hx j)

end SarnakK.Malcev
