module

public import SarnakK.RowsKPass

/-!
# Successive horizontal lifting on a nested family of networks
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
open Overlap OrdinaryLaw MarkGraph Filter Flatten
variable {Z P S : Finset (𝓞 K)} {E G H : Arcs Z P}

variable {e : Coordinates K} {r b m n p q : ℕ} {A : Stage e r} {i : Fin r}
    {X T U : ℝ} {D : ℕ} {x : 𝓞 K} {W : Fin (Module.finrank ℚ K) → ℝ}

set_option maxHeartbeats 1200000 in
theorem lift_rows {s h : ℕ} {H₀ T₀ τ : ℝ} {z : 𝓞 K → MvPolynomial J ℝ}
    (g : ℕ → ℕ) (hg : Monotone g) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hstep : ∀ i : Fin r, RowStep e E X T U h D s (g i.val) (g (i.val+1)))
    (hG : G ⊆ E) (hn : Network G S τ) (hτ : 1 ≤ τ*(D:ℝ)^(g 0))
    (hend : Ends G (fun x => x.val ∈ S)) (hh : A.h = (h:ℝ)) (hs : A.d = s)
    (hm : Model A S z H₀) (hr : RawBook A G s b T₀) (hb : 0 < b)
    (ht : 1 ≤ (b:ℝ)^2*T₀) (ht' : (b:ℝ)^2*T₀ ≤ (D:ℝ)^(g 0)) :
    ∃ G' ⊆ G, ∃ S' ⊆ S, ∃ τ' : ℝ, Network G' S' τ' ∧
      1 ≤ τ'*(D:ℝ)^(g r) ∧ Ends G' (fun x => x.val ∈ S') ∧
      ∀ i : Fin r, Aligned A S' b T U X D (g r) i := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have aux (k : ℕ) (hk : k ≤ r) :
      ∃ G' ⊆ G, ∃ S' ⊆ S, ∃ τ' : ℝ, Network G' S' τ' ∧
        1 ≤ τ'*(D:ℝ)^(g k) ∧ Ends G' (fun x => x.val ∈ S') ∧
        ∀ i : Fin r, i.val < k → Aligned A S' b T U X D (g k) i := by
    induction k with
    | zero =>
      exact ⟨G,Finset.Subset.refl _,S,Finset.Subset.refl _,τ,hn,hτ,hend,
        fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨F,hF,W,hW,t,hw,htw,he,ho⟩ := ih (by omega)
      let i : Fin r := ⟨k,hk⟩
      have hcost := ht'.trans (pow_le_pow_right₀ hd (hg (Nat.zero_le k)))
      obtain ⟨F',hf,W',hw',t',hn',ht',he',hi'⟩ := hstep i (hF.trans hG)
        hw htw he hh hs (hm.subset hW) (hr.subset hF) hb ht hcost i
      refine ⟨F',hf.trans hF,W',hw'.trans hW,t',hn',ht',he',?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|hj'
      · exact (ho j hj').mono hw' hD hX (hg (Nat.le_succ k))
      · exact (show j = i from Fin.ext hj').symm ▸ hi'
  obtain ⟨F,hF,W,hW,t,hw,htw,he,ho⟩ := aux r le_rfl
  exact ⟨F,hF,W,hW,t,hw,htw,he,fun i => ho i i.isLt⟩

end SarnakK.PrimeTransfer.ArchPeriod
