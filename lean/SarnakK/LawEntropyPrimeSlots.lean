module

public import SarnakK.LawEntropyQuota
public import SarnakK.LawEntropyBatch
public import SarnakK.LawEntropyState
public import SarnakK.SlotCRT

/-!
# Genuine prime-ideal slots from a dyadic supply

The slot can be used directly in an entropy packet. Disjoint exponent
ranges give injective prime labels across all cells, including cells
not chosen in the current tuple.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke Seed CellLaw PrimeTransfer
open scoped Classical BigOperators

variable {K S : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L}

abbrev slots [Fintype S] (B : S → Range P G) : EntropySlots K where
  S := S
  J s := (B s).Cell
  I s := (B s).Labels
  p s := (B s).ideal
  finiteResidues := fun s j p => quotientAlphabet ((B s).prime j p).ne_zero
  x s := (B s).x
  twoLabels := fun s j => (B s).two j
  twoResidues := fun s j p =>
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.isPrime_of_prime ((B s).prime j p)).ne_top
  v s := (B s).v
  nonzero := fun s j p => ((B s).prime j p).ne_zero
  mass_pos := fun s => (B s).pos
  norm_pos := fun s => (B s).x_pos
  mass_le := fun s => (B s).quota
  lower := fun s j p => by rw [ideal_quotient_card]; exact (B s).x_lower j p
  upper := fun s j p => by rw [ideal_quotient_card]; exact (B s).x_upper j p
  small_cell := fun s => (B s).cell_small

theorem Range.unique (B : Range P G) {j k : B.Cell} {p : B.Labels j} {q : B.Labels k}
    (h : B.ideal j p = B.ideal k q) : (⟨j,p⟩ : Σ j, B.Labels j) = ⟨k,q⟩ := by
  obtain ⟨hi,hpq⟩ := dyadic_ideal_unique A.T A.inj A.bounds _ _ _ (B.member j p)
    _ (B.member k q) h
  have hc := (B.colour j p).symm.trans ((congrArg₂ G.colour hi hpq).trans (B.colour k q))
  obtain ⟨i,z⟩ := j
  obtain ⟨a,b⟩ := k
  have hia : i = a := Subtype.ext hi
  subst a
  have hzb : z = b := Subtype.ext hc
  subst b
  have hpq' : p = q := Subtype.ext hpq
  subst q
  rfl

variable [Fintype S] (B : S → Range P G)

theorem slots_prime (l : Labels (slots B).J (slots B).I) :
    ((slots B).ideals l).IsPrime := Ideal.isPrime_of_prime ((B l.1).prime l.2.1 l.2.2)

theorem slots_injective (hd : Pairwise (fun s t => Disjoint (B s).bands (B t).bands)) :
    Function.Injective (slots B).ideals := by
  rintro ⟨s,j,p⟩ ⟨t,k,q⟩ h
  have hst : s = t := by
    obtain ⟨hi,_⟩ := dyadic_ideal_unique A.T A.inj A.bounds _ _ _ ((B s).member j p)
      _ ((B t).member k q) h
    by_contra hn
    exact Finset.disjoint_left.mp (hd hn) j.1.property (hi.symm ▸ k.1.property)
  subst t
  exact congrArg (Sigma.mk s) ((B s).unique h)

theorem slots_pairwise (hd : Pairwise (fun s t => Disjoint (B s).bands (B t).bands)) :
    Pairwise (fun l r => IsCoprime ((slots B).ideals l) ((slots B).ideals r)) :=
  label_coprime _ (slots_injective B hd) (slots_prime B) (slots B).ne

def Range.cost (Y : Range P G) :=
  Real.exp (2 * Y.v⁻¹) * (1 + 8 * bins K C L * Y.stop / P.c)

theorem slots_penalty (b : (slots B).Tuple) :
    (slots B).penalty b ≤ ∏ s, (B s).cost := by
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro s _
    have hx := (slots B).norm_pos s (b s)
    unfold EntropySlots.rowRatio
    positivity
  intro s _
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left ((B s).density (b s)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  ring

end SarnakK.OrdinaryLaw.EntropyGrid
