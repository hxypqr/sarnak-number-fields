module

public import SarnakK.LawEntropyStage
public import SarnakK.IdealLaw

/-!
# A second row imposes an extra ideal congruence

Two distinct rows can share many labels. Choose just one differing slot
of the second row. Its ideal is coprime to the whole first row, hence a
common pair of sites agrees modulo the first product and the extra ideal.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped Classical

variable {R B V S : Type} [CommRing R] [Fintype S] {I : S → Type}
    (p : (Σ s, I s) → Ideal R)
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))

def rowModulus (d : ∀ s, I s) : Ideal R := ⨅ s, p ⟨s,d s⟩

include hp in
theorem rowModulus_product (d : ∀ s, I s) :
    rowModulus p d = ∏ s, p ⟨s,d s⟩ := by
  symm
  have h : Pairwise (fun s t => IsCoprime (p ⟨s,d s⟩) (p ⟨t,d t⟩)) := by
    intro s t hst
    exact hp (fun he => hst (congrArg Sigma.fst he))
  simpa [rowModulus] using Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (J := fun s => p ⟨s,d s⟩) (s := Finset.univ) (fun _ _ _ _ hst => h hst)

include hp in
theorem rowModulus_extra (d : ∀ s, I s) (t : S) (i : I t) (hne : d t ≠ i) :
    IsCoprime (rowModulus p d) (p ⟨t,i⟩) := by
  apply IsCoprime.symm
  refine IdealLaw.coprime_all _ (fun s => p ⟨s,d s⟩) (fun s => hp ?_)
  intro he
  have hts : t = s := congrArg Sigma.fst he
  subst s
  exact hne (eq_of_heq (Sigma.mk.inj he).2).symm

variable (r : B → ∀ s i, R ⧸ p ⟨s,i⟩) (v : V → R)

def stageResidues (b : B) (x : V) (s : S) (i : I s) : R ⧸ p ⟨s,i⟩ :=
  r b s i + Ideal.Quotient.mk _ (v x)

omit [Fintype S] in
theorem rowHits_agree (a : ∀ s i, R ⧸ p ⟨s,i⟩)
    {b : B} {d : ∀ s, I s} {x y : V}
    (hx : rowHits a (stageResidues p r v) b x d)
    (hy : rowHits a (stageResidues p r v) b y d) (s : S) :
    Ideal.Quotient.mk (p ⟨s,d s⟩) (v x) = Ideal.Quotient.mk (p ⟨s,d s⟩) (v y) :=
  add_left_cancel ((hx s).trans (hy s).symm)

omit [Fintype S] in
theorem rowHits_agree_modulus (a : ∀ s i, R ⧸ p ⟨s,i⟩)
    {b : B} {d : ∀ s, I s} {x y : V}
    (hx : rowHits a (stageResidues p r v) b x d)
    (hy : rowHits a (stageResidues p r v) b y d) :
    Ideal.Quotient.mk (rowModulus p d) (v x) = Ideal.Quotient.mk (rowModulus p d) (v y) :=
  Ideal.Quotient.eq.mpr (Ideal.mem_iInf.mpr fun s =>
    Ideal.Quotient.eq.mp (rowHits_agree p r v a hx hy s))

include hp in
theorem rowHits_separated (a : ∀ s i, R ⧸ p ⟨s,i⟩)
    (hsep : ∀ (d : ∀ s, I s) (t : S) (i : I t), d t ≠ i →
      IsCoprime (rowModulus p d) (p ⟨t,i⟩) → ∀ x y,
      Ideal.Quotient.mk (rowModulus p d) (v x) = Ideal.Quotient.mk (rowModulus p d) (v y) →
      Ideal.Quotient.mk (p ⟨t,i⟩) (v x) = Ideal.Quotient.mk (p ⟨t,i⟩) (v y) → x = y)
    (b : B) (d j : ∀ s, I s) (hne : d ≠ j) :
    Set.Subsingleton {x | rowHits a (stageResidues p r v) b x d ∧
      rowHits a (stageResidues p r v) b x j} := by
  obtain ⟨t,ht⟩ : ∃ t, d t ≠ j t := not_forall.mp (fun he => hne (funext he))
  intro x hx y hy
  exact hsep d t (j t) ht (rowModulus_extra p hp d t (j t) ht) x y
    (rowHits_agree_modulus p r v a hx.1 hy.1) (rowHits_agree p r v a hx.2 hy.2 t)

end SarnakK.CellLaw
