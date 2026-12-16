module

public import SarnakK.PrefixBridgeKernel

/-!
# Arithmetic data for an actual prefix family

A record specifies its initial ideal and one label in one cell per
slot. Its multiplier has exactly their product ideal. Coprimality
with the reduced modulus and the variance on the full modulus follow
from the cell hypotheses. If the initial ideals are distinct, the
multiplier already determines the entire record.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]

abbrev PrefixPath (A : Type) (I : ∀ s, J s → Type) := A × (∀ s, Σ j, I s j)

def prefixTuple (u : PrefixPath A I) (s : S) : J s := (u.2 s).1

structure PrefixFrame (P : Labels J I → Ideal (𝓞 K)) (m : A → Ideal (𝓞 K)) where
  nz : ∀ t, P t ≠ ⊥
  pair : Pairwise (fun i j => IsCoprime (P i) (P j))
  start : ∀ x, m x ≠ ⊥
  c : Ideal (𝓞 K)
  hc : c ≠ ⊥
  cm : ∀ x, c ≤ m x
  coprime : IsCoprime c (⨅ t, P t)
  a : A → ℝ
  apos : ∀ x, 0 ≤ a x
  amass : ∑ x, a x = 1
  W : (𝓞 K ⧸ c) → ℝ
  keep : ∀ z, 0 ≤ W z
  truncate : ∀ z, W z ≤ initialPrefixWeight m cm a z
  units : ∀ u : 𝓞 K ⧸ c, IsUnit u → ∀ z, W (u*z) = W z
  p : ∀ s, J s → ℝ
  pos : ∀ s j, 0 ≤ p s j
  mass : ∀ s, ∑ j, p s j = 1
  d : PrefixPath A I → 𝓞 K
  factor : ∀ u, Ideal.span {d u} = m u.1 * ∏ s, P ⟨s,u.2 s⟩
  scale : (∀ s, J s) → ℝ
  positive : ∀ j, 0 < scale j
  minimum : ∀ u, scale (prefixTuple u) ≤ (Ideal.absNorm (Ideal.span {d u}) : ℝ)

variable {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} (F : PrefixFrame P m)

omit [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] in
theorem PrefixFrame.nonzero (u : PrefixPath A I) : F.d u ≠ 0 := by
  refine mt Ideal.span_singleton_eq_bot.mpr ?_
  rw [F.factor]
  exact mul_ne_zero (F.start _) (Finset.prod_ne_zero_iff.mpr fun _ _ => F.nz _)

omit [DecidableEq S] [∀ s, DecidableEq (J s)] in
theorem PrefixFrame.along (u : PrefixPath A I) :
    IsCoprime (exclusionLevel P u) (Ideal.span {F.d u}) := by
  rw [F.factor]
  refine exclusionLevel_coprime P u fun s i hi => IsCoprime.mul_left ?_ ?_
  · obtain ⟨x,hx,y,hy,he⟩ := Ideal.isCoprime_iff_exists.mp F.coprime
    exact Ideal.isCoprime_iff_exists.mpr ⟨x,F.cm u.1 hx,y,Ideal.mem_iInf.mp hy _,he⟩
  · refine IsCoprime.prod_left fun t _ => F.pair ?_
    intro h
    have hst : t = s := congrArg Sigma.fst h
    subst t
    have hz : u.2 s = ⟨(u.2 s).1,i⟩ := eq_of_heq (Sigma.mk.inj h).2
    exact hi (eq_of_heq (Sigma.mk.inj hz.symm).2)

omit [Fintype S] [DecidableEq S] [Fintype A] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)] [NumberField K] in
theorem exclusionLevel_across (P : Labels J I → Ideal (𝓞 K)) (u : PrefixPath A I)
    {b : 𝓞 K} (hb : IsCoprime (⨅ t, P t) (Ideal.span {b})) :
    IsCoprime (exclusionLevel P u) (Ideal.span {b}) := by
  obtain ⟨x,hx,y,hy,he⟩ := Ideal.isCoprime_iff_exists.mp hb
  exact Ideal.isCoprime_iff_exists.mpr ⟨x,period_le_exclusionLevel P u hx,y,hy,he⟩

variable [∀ t, Fintype (𝓞 K ⧸ P t)]

@[instance_reducible] def PrefixFrame.periodType : Fintype (𝓞 K ⧸ ⨅ t, P t) :=
  Fintype.ofEquiv _ (Ideal.quotientInfRingEquivPiQuotient P F.pair).toEquiv.symm

include F in
theorem PrefixFrame.period_ne : (⨅ t, P t) ≠ ⊥ := by
  let _ := F.periodType
  exact Ideal.absNorm_eq_zero_iff.not.mp
    ((Ideal.absNorm_ne_zero_iff _).mpr (inferInstance : Finite (𝓞 K ⧸ ⨅ t, P t)))

include F in
theorem PrefixFrame.level_ne (u : PrefixPath A I) : exclusionLevel P u ≠ ⊥ :=
  fun he => F.period_ne (bot_unique ((period_le_exclusionLevel P u).trans he.le))

def PrefixFrame.atom (u : PrefixPath A I) : (𝓞 K ⧸ exclusionLevel P u) → ℝ :=
  quotientWeight P F.p F.a u (exclusionLevel_le P u)

omit [DecidableEq S] [∀ s, DecidableEq (J s)] in
theorem PrefixFrame.atom_unit (u : PrefixPath A I) (t : 𝓞 K ⧸ exclusionLevel P u) (ht : IsUnit t)
    (z : 𝓞 K ⧸ exclusionLevel P u) : F.atom u (t*z) = F.atom u z :=
  quotientWeight_unit P F.p F.a u (exclusionLevel_le P u) t ht z

variable [∀ t, Nontrivial (𝓞 K ⧸ P t)]

omit [DecidableEq S] [∀ s, DecidableEq (J s)] in
theorem PrefixFrame.atom_nonneg (u : PrefixPath A I) (z : 𝓞 K ⧸ exclusionLevel P u) :
    0 ≤ F.atom u z :=
  quotientWeight_nonneg P F.p F.a u (exclusionLevel_le P u) F.apos F.pos z

def PrefixFrame.cap (u : PrefixPath A I) : ℝ :=
  letI := F.periodType
  ∑ z, F.atom u (Ideal.Quotient.factor (period_le_exclusionLevel P u) z)

theorem PrefixFrame.atom_bounded (u : PrefixPath A I) (z : 𝓞 K ⧸ exclusionLevel P u) :
    F.atom u z ≤ F.cap u := by
  let _ := F.periodType
  obtain ⟨x,rfl⟩ := Ideal.Quotient.factor_surjective (period_le_exclusionLevel P u) z
  exact Finset.single_le_sum (fun _ _ => F.atom_nonneg u _) (Finset.mem_univ x)

def PrefixFrame.variance : ℝ :=
  letI := F.periodType
  𝔼 z, ((∑ u, F.atom u (Ideal.Quotient.factor (period_le_exclusionLevel P u) z)) - 1)^2

omit [∀ t, Nontrivial (𝓞 K ⧸ P t)] in
theorem PrefixFrame.variance_nonneg : 0 ≤ F.variance := by
  let _ := F.periodType
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem PrefixFrame.variance_le [∀ s j, Nontrivial (I s j)] (d η : S → ℝ)
    (hd : ∀ s, 0 ≤ d s) (hη : ∀ s, 0 ≤ η s)
    (hatom : ∀ s j i, F.p s j * Ideal.absNorm (P ⟨s,⟨j,i⟩⟩) ≤ d s * Fintype.card (I s j))
    (hrecip : ∀ s j, ∑ i, (Ideal.absNorm (P ⟨s,⟨j,i⟩⟩) : ℝ)⁻¹ ≤ η s)
    (hcost : ∑ s, (d s + 4 * η s) ≤ 1/2) :
    F.variance ≤ 2 * ∑ s, (d s + 4 * η s) := by
  let _ := F.periodType
  refine quotientWeight_variance P F.p F.a F.pair (exclusionLevel P) (exclusionLevel_le P)
    (period_le_exclusionLevel P) F.amass d η F.mass F.pos hd hη ?_ ?_ hcost
  · intro s j i
    rw [ideal_quotient_card]
    exact hatom s j i
  · intro s j
    simp only [ideal_quotient_card]
    exact hrecip s j

omit [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] [∀ t, Fintype (𝓞 K ⧸ P t)] in
theorem PrefixFrame.ideal_injective (hm : Function.Injective m) :
    Function.Injective (fun u => Ideal.span ({F.d u} : Set (𝓞 K))) := by
  intro u v he
  change Ideal.span {F.d u} = Ideal.span {F.d v} at he
  have hv : u.2 = v.2 := by
    funext s
    by_contra hn
    have h₁ : P ⟨s,u.2 s⟩ ∣ m u.1 * ∏ t, P ⟨t,u.2 t⟩ :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t => P ⟨t,u.2 t⟩) (Finset.mem_univ s)) _
    rw [← F.factor u,he,F.factor v] at h₁
    have h₂ : IsCoprime (m v.1 * ∏ t, P ⟨t,v.2 t⟩) (P ⟨s,u.2 s⟩) := by
      refine IsCoprime.mul_left ?_ (IsCoprime.prod_left fun t _ => F.pair ?_)
      · obtain ⟨x,hx,y,hy,hxy⟩ := Ideal.isCoprime_iff_exists.mp F.coprime
        exact Ideal.isCoprime_iff_exists.mpr ⟨x,F.cm v.1 hx,y,Ideal.mem_iInf.mp hy _,hxy⟩
      · intro h
        have hts : t = s := congrArg Sigma.fst h
        subst t
        exact hn (eq_of_heq (Sigma.mk.inj h).2).symm
    have hp : P ⟨s,u.2 s⟩ ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
    exact hp (Ideal.isUnit_iff.mp (h₂.symm.isUnit_of_dvd h₁))
  have h₃ := F.factor u
  rw [he,F.factor v,hv] at h₃
  have hg : (∏ t, P ⟨t,v.2 t⟩) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => F.nz _
  exact Prod.ext (hm (mul_right_cancel₀ hg h₃.symm)) hv

omit [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] [∀ t, Fintype (𝓞 K ⧸ P t)] in
theorem PrefixFrame.injective (hm : Function.Injective m) : Function.Injective F.d := by
  intro u v he
  exact F.ideal_injective hm (congrArg (fun x : 𝓞 K => Ideal.span {x}) he)

theorem prefix_nonempty_of_mass {X : Type} [Fintype X] (a : X → ℝ) (h : ∑ x, a x = 1) :
    Nonempty X := by
  by_contra hn
  let _ : IsEmpty X := not_nonempty_iff.mp hn
  simp at h

omit [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] [∀ t, Fintype (𝓞 K ⧸ P t)]
    [∀ t, Nontrivial (𝓞 K ⧸ P t)] in
include F in
theorem PrefixFrame.hasPaths [∀ s j, Nontrivial (I s j)] : Nonempty (PrefixPath A I) := by
  let j := fun s => Classical.choice (prefix_nonempty_of_mass (F.p s) (F.mass s))
  exact ⟨(Classical.choice (prefix_nonempty_of_mass F.a F.amass),
    fun s => ⟨j s,Classical.choice (inferInstance : Nonempty (I s (j s)))⟩)⟩

omit [∀ s, DecidableEq (J s)] [∀ s j, DecidableEq (I s j)]
    [∀ t, Fintype (𝓞 K ⧸ P t)] in
theorem PrefixFrame.count_bound (hm : Function.Injective m) (b : Finset (𝓞 K))
    (hb : ∀ u, F.d u ∈ b) : Fintype.card (PrefixPath A I) ≤ b.card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun u => (⟨F.d u,hb u⟩ : ↥b))
    (fun _ _ h => F.injective hm (congrArg Subtype.val h))

omit [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] [∀ t, Fintype (𝓞 K ⧸ P t)]
    [∀ t, Nontrivial (𝓞 K ⧸ P t)] in
theorem PrefixFrame.label_le [∀ s j, Nontrivial (I s j)] {H : ℝ}
    (h : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ H) (t : Labels J I) :
    (Ideal.absNorm (P t) : ℝ) ≤ H := by
  obtain ⟨s,j⟩ := t
  obtain ⟨⟨x,f⟩⟩ := F.hasPaths
  let u : PrefixPath A I := (x,Function.update f s j)
  have hs : u.2 s = j := Function.update_self _ _ _
  have ht : P ⟨s,j⟩ ∣ Ideal.span ({F.d u} : Set (𝓞 K)) := by
    rw [F.factor]
    refine dvd_mul_of_dvd_right ?_ _
    simpa only [hs] using (Finset.dvd_prod_of_mem (fun t => P ⟨t,u.2 t⟩) (Finset.mem_univ s))
  have hp : 0 < Ideal.absNorm (Ideal.span {F.d u}) := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (F.nonzero u)))
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hp (map_dvd Ideal.absNorm ht))).trans (h u)

end SarnakK.OrdinaryLaw