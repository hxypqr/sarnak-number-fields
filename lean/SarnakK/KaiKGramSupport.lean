module

public import SarnakK.KaiKGramParam
public import SarnakK.MixedKKaiGram

/-!
# The exact support of the Type II Gram pairing

The two-generator sum is reindexed by a unit and one lattice variable.
The support of the sum is specified arithmetically, without referring
to the values of the observable.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "R" => 𝓞 K

def gramPoint (m : ℕ) (a b : R) (p : R × R) : R × R :=
  (quot m (a*p.2),quot m ((p.1*b)*p.2))

def gramWord (m : ℕ) (W : R → ℂ) (a b ε u : R) : ℂ :=
  W (quot m (a*u)) * conj (W (quot m ((ε*b)*u)))

def gramInputs (e : Coordinates K) (N : ℕ) (a b : R)
    (T D : IdlK) (E U : Finset R) : Finset (R × R) :=
  (E ×ˢ U).filter fun p => p.2 ≠ 0 ∧ common T D p.2 ∧
    quot T.absNorm (a*p.2) ∈ centredBox e N ∧
    quot T.absNorm ((p.1*b)*p.2) ∈ centredBox e N

structure GramCover (e : Coordinates K) (N : ℕ) (a b : R)
    (T : IdlK) (E U : Finset R) : Prop where
  units : ∀ ε ∈ E, IsUnit ε
  covers : ∀ x ∈ centredBox e N, ∀ y ∈ centredBox e N,
    ∀ ε u : R, IsUnit ε → u ≠ 0 → a*u = (T.absNorm:R)*x →
      (ε*b)*u = (T.absNorm:R)*y → ε ∈ E ∧ u ∈ U

variable {e : Coordinates K} {N : ℕ} {I J T D : Ideal (𝓞 K)}
    {a b : 𝓞 K} {L : ℝ} {E U : Finset (𝓞 K)}

theorem gramPoint_mem (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U) {p : R × R} (hp : p ∈ gramInputs e N a b T D E U) :
    gramPoint T.absNorm a b p ∈ fiber e N (D*I) ×ˢ fiber e N (D*J) ∧
    (T.absNorm:R)*(gramPoint T.absNorm a b p).1 = a*p.2 ∧
    (T.absNorm:R)*(gramPoint T.absNorm a b p).2 = (p.1*b)*p.2 := by
  obtain ⟨he,hn,hu,hx,hy⟩ := Finset.mem_filter.mp hp
  have hε := hc.units _ (Finset.mem_product.mp he).1
  obtain ⟨h₁,h₂,h₃⟩ := ha.reconstruct hn hu
  obtain ⟨h₄,h₅,h₆⟩ := hb.reconstruct_unit hn hu hε
  exact ⟨Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hx,h₂,h₃.symm.trans (mul_comm ..)⟩,
     Finset.mem_filter.mpr ⟨hy,h₅,h₆.symm.trans (mul_comm ..)⟩⟩,h₁,h₄⟩

theorem gramPoint_inj (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U) :
    Set.InjOn (gramPoint T.absNorm a b) (gramInputs e N a b T D E U : Set (R × R)) := by
  intro p hp q hq he
  have hn := (Finset.mem_filter.mp hp).2.1
  obtain ⟨_,hp₁,hp₂⟩ := gramPoint_mem ha hb hc hp
  obtain ⟨_,hq₁,hq₂⟩ := gramPoint_mem ha hb hc hq
  rw [he] at hp₁ hp₂
  have h : p.2 = q.2 := mul_left_cancel₀ ha.nz (hp₁.symm.trans hq₁)
  have h' := hp₂.symm.trans hq₂
  rw [← h] at h'
  exact Prod.ext (mul_right_cancel₀ hb.nz (mul_right_cancel₀ hn h')) h

theorem gramPoint_onto (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U) :
    Set.SurjOn (gramPoint T.absNorm a b) (gramInputs e N a b T D E U : Set (R × R))
      (fiber e N (D*I) ×ˢ fiber e N (D*J) : Finset (R × R)) := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  obtain ⟨hx,hx',hi⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hy',hj⟩ := Finset.mem_filter.mp hy
  obtain ⟨ε,u,hε,hn,hu,h₁,h₂⟩ := shared_parameters ha hb hx' hy'
    ((mul_comm ..).trans hi.symm) ((mul_comm ..).trans hj.symm)
  obtain ⟨he,hv⟩ := hc.covers _ hx _ hy ε u hε hn h₁ h₂
  have hq₁ := quot_eq ha.pos h₁
  have hq₂ := quot_eq ha.pos h₂
  exact ⟨(ε,u),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,hv⟩,hn,hu,
    hq₁.symm ▸ hx,hq₂.symm ▸ hy⟩,Prod.ext hq₁ hq₂⟩

theorem generator_pairing (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U) (D : IdlK) (W : R → ℂ) :
    generators e N W (D*I) * conj (generators e N W (D*J)) =
      ∑ p ∈ gramInputs e N a b T D E U, gramWord T.absNorm W a b p.1 p.2 := by
  have he : generators e N W (D*I) * conj (generators e N W (D*J)) =
      ∑ p ∈ fiber e N (D*I) ×ˢ fiber e N (D*J), W p.1 * conj (W p.2) := by
    rw [generators,generators,map_sum,Finset.sum_mul_sum,Finset.sum_product]
    rfl
  rw [he]
  symm
  refine Finset.sum_bij (fun p _ => gramPoint T.absNorm a b p)
    (fun _ hp => (gramPoint_mem ha hb hc hp).1)
    (fun _ hp _ hq he => gramPoint_inj ha hb hc hp hq he) ?_ (fun _ _ => rfl)
  intro p hp
  obtain ⟨q,hq,heq⟩ := gramPoint_onto ha hb hc hp
  exact ⟨q,hq,heq⟩

theorem gram_expansion (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U)
    (hi : splitAt K N < I.absNorm) (hj : splitAt K N < J.absNorm) (W : R → ℂ) :
    gram e N W I J =
      ∑ D ∈ window K (ceilingNorm K N) with splitAt K N < D.absNorm,
        (weight D:ℂ) * ∑ p ∈ gramInputs e N a b T D E U, gramWord T.absNorm W a b p.1 p.2 := by
  rw [gram,rowGram,Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hd : splitAt K N < D.absNorm
  · rw [ite_eq_left hd,longPairs,longPairs,ite_eq_left ⟨hd,hi⟩,ite_eq_left ⟨hd,hj⟩,
      mul_assoc,generator_pairing ha hb hc]
  simp [longPairs,hd]

end SarnakK.PrimeClasses.Kai.Vaughan
