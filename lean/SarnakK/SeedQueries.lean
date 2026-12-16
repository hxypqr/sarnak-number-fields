module

public import SarnakK.SeedPrincipal

/-!
# Low multiplicity at a translated query

Write d = b a with a the fixed denominator and put u = a s.
The image of x under the query is d x + b u. The multiplicity
counts only the weaker divisors b. The modulus resolves all d and
all small prime ideals. It need not be squarefree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K α β : Type} [Field K] [NumberField K] {T : Ideal (𝓞 K)}

omit [NumberField K] in
theorem query_lift (S : Finset α) (p : α → Ideal (𝓞 K)) (a u : 𝓞 K)
    (hc : IsCoprime (Ideal.span {a}) (⨅ i ∈ S, p i)) :
    ∃ v : 𝓞 K, ∀ i ∈ S, a*v - u ∈ p i := by
  have hm : u ∈ Ideal.span {a} ⊔ (⨅ i ∈ S, p i) := by
    rw [Ideal.isCoprime_iff_sup_eq.mp hc]
    exact Submodule.mem_top
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hx
  refine ⟨v,fun i hi => ?_⟩
  rw [sub_add_cancel_left]
  exact (p i).neg_mem (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hy i) hi)

def weakCount (T : Ideal (𝓞 K)) (B : Finset β) (b : β → 𝓞 K) (z : 𝓞 K ⧸ T) : ℝ :=
  ∑ d ∈ B, if Ideal.Quotient.mk T (b d) ∣ z then 1 else 0

def invNorm (b : 𝓞 K) : ℝ := (Ideal.absNorm (Ideal.span {b}) : ℝ)⁻¹

set_option maxHeartbeats 1800000 in
theorem query_tail [Fintype (𝓞 K ⧸ T)] (hT : T ≠ ⊥)
    (S : Finset α) (p : α → Ideal (𝓞 K)) (ht : ∀ i, T ≤ p i)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (a u : 𝓞 K) (ha : IsCoprime (Ideal.span {a}) (⨅ i ∈ S, p i))
    (B : Finset β) (b : β → 𝓞 K)
    (hr : ∀ d ∈ B, T ≤ Ideal.span {b d*a}) (hn : ∀ d ∈ B, b d*a ≠ 0)
    {t U : ℝ} (ht' : 0 < t) (hU : 0 ≤ U) (m j : ℕ) :
    let w := fun i => (Ideal.absNorm (p i) : ℝ)⁻¹
    let μ := ∑ d ∈ B, invNorm (b d*a)
    0 < μ → (∀ d ∈ B, ∃ F ⊆ S, F.card = m ∧
      (j:ℝ) + t ≤ (∑ i ∈ S, w i) - (∑ i ∈ F, w i) ∧ ∀ i ∈ F, b d ∈ p i) →
    (∑ d ∈ B, (μ⁻¹ * invNorm (b d*a)) *
      𝔼 x : 𝓞 K ⧸ T, if weakCount T B b
        (Ideal.Quotient.mk T (b d*a) * x + Ideal.Quotient.mk T (b d*u)) < U
        then (1:ℝ) else 0) ≤
      (∑ i ∈ S, w i) / t^2 +
        μ⁻¹ * (U * (((∑ i ∈ S, w i) / ((m:ℝ)+1))^j * symMass S w m)) := by
  intro w μ hμ hf
  have law := ideal_hit_law S p ht hT hc
  have hpush := principal_domination B (fun d => b d*a) (fun d => b d*u) b hr hn
    (fun d _ => dvd_mul_right _ _) (fun d _ => dvd_mul_right _ _) hμ
  have h1 : ∑ d ∈ B, μ⁻¹ * invNorm (b d*a) = 1 := by
    rw [← mul_sum]
    exact inv_mul_cancel₀ hμ.ne'
  have hw (i : α) (_ : i ∈ S) : 0 ≤ w i := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hρ (d : β) (_ : d ∈ B) : 0 ≤ μ⁻¹ * invNorm (b d*a) := by
    unfold invNorm
    positivity
  let Z (i : β) (x : 𝓞 K ⧸ T) :=
    Ideal.Quotient.mk T (b i*a) * x + Ideal.Quotient.mk T (b i*u)
  have hpush' : DominatedImage B (fun i => μ⁻¹ * invNorm (b i*a)) Z
      (weakCount T B b) μ := by
    intro g hg
    refine (hpush g hg).trans_eq ?_
    refine congrArg (fun x : ℝ => μ⁻¹ * x) (expect_congr rfl fun z _ => ?_)
    refine congrArg (fun x : ℝ => x * g z) (sum_congr rfl fun i _ => ?_)
    by_cases hi : Ideal.Quotient.mk T (b i) ∣ z <;> simp [hi]
  refine law.low_multiplicity hw B _ hρ h1 Z (weakCount T B b) hμ hpush' ht' hU m j ?_
  obtain ⟨v,hv⟩ := query_lift S p a u ha
  intro d hd
  obtain ⟨F,hF,hc',hj,hb⟩ := hf d hd
  exact ⟨F,hF,hc',hj,Equiv.addRight (Ideal.Quotient.mk T v),forced_union S p ht hF a (b d) u v hb hv⟩

end SarnakK.Seed
