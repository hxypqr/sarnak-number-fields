module

public import SarnakK.HeckeBridgeSignal
public import SarnakK.HeckeBridgeAlternative

/-!
# The subgroup and central branches of a quantitative kernel descent
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle
open Hecke LiftScale
variable {e : Coordinates K} {P : Finset (𝓞 K)}
    {d : ↥P} {r : PrimeAlphabet P d} {i h u v w k n L M j a : ℕ}
    {S : Bundle K G B} {T : Bundle K H B}
    {tests : Set (↥(cube e (2^i*h)) → G ⧸ S.Γ → ℝ)}
    {F : ↥(cube e (2^i*h)) → G ⧸ S.Γ → ℝ}
local notation "W" => Slice (cubeClasses e P (2^i*h)) d r
variable [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

variable [∀ d, Fintype (PrimeAlphabet P d)]

/-- A catalogue of all proper subgroups usable at this scale, with
the exceptional set for their projected factorizations. No observable
or additional slicing decisions enter the catalogue. -/
structure Catalogue (S : Bundle K G B) (e : Coordinates K) (C : Predicate K)
    (n k i h u v w L M : ℕ) (Z : CentralLine S.Γ) (P : Finset (𝓞 K))
    [∀ d, Fintype (PrimeAlphabet P d)] where
  count : ℕ
  card : count ≤ v
  candidate : Fin count → Alternative S
  bounded : ∀ j, (candidate j).Bounded C n k v w
  exceptional : ∀ d, PrimeAlphabet P d → Prop
  budget : density (ratio K i) exceptional ≤ (u:ℝ)⁻¹
  resolve : ∀ d r, ¬ exceptional d r → ∀ l ∈ S.paths,
    (∀ t, S.φ (l t) = S.base (site (origin e (2^i*h) P d r) d.val t)) →
    ∀ (q : ℕ), 0 < q → q ≤ u → ∀ x : Slice (cubeClasses e P (2^i*h)) d r,
    (∀ a : G, ∀ z ∈ S.Γ, l (pivot e (address e (2^i*h) P d r x) q) = a*z →
      ∀ m : ℕ, M ≤ m → (∀ x y, dist (a*x) (a*y) ≤ m * dist x y) →
      S.Signal e Z L m u
        (renormalize l a z (pivot e (address e (2^i*h) P d r x) q) q)) →
      ∃ j, (candidate j).Realizes e (2^i*h) d.val (origin e (2^i*h) P d r) l

variable {C : Predicate K} [PseudoMetricSpace H] [IsIsometricSMul Hᵐᵒᵖ H]
    {π : CentralMap S.Γ T.Γ}

/-- The factor proof separates the analytic input on a normalized
polynomial orbit from all decisions involving observables and rows. -/
def makeFactor (hπ : QuotientData S T π)
    (hz : π.line.Length j) (hm : π.MetricLift a) (hku : k*j ≤ u)
    (hT : ∃ k', k*(1+a) ≤ k' ∧ Data C T n k' ∧ (k'+1)^2 ≤ v)
    (_hrep : Representatives S.Γ M) (hg : HasGrades e S.paths)
    (hc : ∀ x, (fun _ => x) ∈ S.paths)
    (A : Catalogue S e C n k i h u v w L M π.line P)
    (hp : ∀ d : ↥P, d.val ≠ 0)
    (hi : ∀ p ∈ P, ∀ q : ℕ, 0 < q → q ≤ w → ∃ b, ResidueInverse p q b)
    (hf : ∀ F ∈ tests, Regular e (2^i*h) k S.Γ F) (hk : k ≤ u) :
    (Kernel e C).Factor i h (S.problem e (2^i*h) P tests) n u v L where
  quotient := T.problem e (2^i*h) P (regularTests e (2^i*h) (k*(1+a)) T.Γ)
  center := hπ.central e P _ hz hm hf
  lip := by
    change (k:ℝ)*j ≤ u
    exact_mod_cast hku
  down := by
    obtain ⟨k',h₁,h₂,h₃⟩ := hT
    exact h₂.holds hp (fun F (hf : Regular e (2^i*h) (k*(1+a)) T.Γ F) => hf.mono h₁) h₃
  count := A.count
  card := A.card
  family j := (A.candidate j).child e P (2^i*h) k
  smaller j := (A.candidate j).smaller
  child j := (A.bounded j).holds _ hp
  exceptional := A.exceptional
  budget := A.budget
  factor := by
    rintro d r he F hF y ⟨l,hl,hφ,hy⟩ hit
    obtain ⟨k',q,x,ψ,hk',hk'',hq,hq',hψ,hmean⟩ :=
      extract_test (hπ.central e P _ hz hm hf) hz rfl (hp d) ((hf F hF).mono hk) hy hit
    have ha := A.resolve d r he l hl hφ q hq hq' x
    obtain ⟨j,hj⟩ := ha (fun a z hz' h₀ m _ hlip =>
      ⟨renormalize_mem hg hc hl _ _ _ _,renormalize_zero h₀,k',_,hk',hk'',
        hψ.translate a hlip,by rwa [hψ.normalized_mean l a hz' _ L q]⟩)
    exact ⟨j,(A.candidate j).pulls (hp d) (hf F hF) hy hj
      (fun h => hi _ d.property _ h (A.bounded j).small)⟩

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
