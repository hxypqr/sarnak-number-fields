module

public import SarnakK.EntropyStep

/-!
# Public data and messages on a finite measure space

Take the actual joint distribution of the public record and the full tuple
of messages. On a public cell of mass zero the choice of a conditional law
is immaterial. A point mass there makes the finite entropy step applicable
without a positivity assumption on the cells.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open MeasureTheory
open scoped Classical

variable {Ω B X V D : Type} [MeasurableSpace Ω] [Fintype B] [Fintype X]
  [Fintype V] [Fintype D]

def jointCell (u : Ω → B) (a : Ω → X) (b : B) (x : X) : Set Ω :=
  {s | u s = b ∧ a s = x}

def publicMass (μ : Measure Ω) (u : Ω → B) (a : Ω → X) (b : B) : ℝ :=
  ∑ x, μ.real (jointCell u a b x)

def atomLaw [Nonempty X] (μ : Measure Ω) (u : Ω → B) (a : Ω → X) (b : B) (x : X) : ℝ :=
  if publicMass μ u a b = 0 then (if x = Classical.arbitrary X then 1 else 0)
  else μ.real (jointCell u a b x) / publicMass μ u a b

variable (μ : Measure Ω) (u : Ω → B) (a : Ω → X)

omit [Fintype B] in
theorem publicMass_nonneg (b : B) : 0 ≤ publicMass μ u a b :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

omit [Fintype B] in
theorem atomLaw_nonneg [Nonempty X] (b : B) (x : X) : 0 ≤ atomLaw μ u a b x := by
  unfold atomLaw
  split
  · split <;> norm_num
  exact div_nonneg measureReal_nonneg (publicMass_nonneg μ u a b)

omit [Fintype B] in
theorem atomLaw_sum [Nonempty X] (b : B) : ∑ x, atomLaw μ u a b x = 1 := by
  by_cases hz : publicMass μ u a b = 0
  · simp [atomLaw,hz]
  simp only [atomLaw,ite_eq_right hz,← Finset.sum_div]
  exact div_self hz

omit [Fintype B] in
theorem publicMass_mul_atomLaw [Nonempty X] (b : B) (x : X) :
    publicMass μ u a b * atomLaw μ u a b x = μ.real (jointCell u a b x) := by
  by_cases hz : publicMass μ u a b = 0
  · rw [hz,zero_mul]
    refine le_antisymm measureReal_nonneg ?_
    exact (Finset.single_le_sum (f := fun y => μ.real (jointCell u a b y))
      (fun _ _ => measureReal_nonneg) (Finset.mem_univ x)).trans_eq hz
  rw [atomLaw,ite_eq_right hz,mul_div_cancel₀ _ hz]

theorem integral_jointCells
    (hm : ∀ b x, MeasurableSet (jointCell u a b x))
    (F : B → X → Ω → ℝ) (hf : ∀ b x, Integrable (F b x) μ) :
    (∫ s, F (u s) (a s) s ∂μ) =
      ∑ b, ∑ x, ∫ s in jointCell u a b x, F b x s ∂μ := by
  let S (i : B × X) := jointCell u a i.1 i.2
  let g (s : Ω) := F (u s) (a s) s
  have hall : (⋃ i, S i) = Set.univ := by
    exact Set.eq_univ_of_forall fun s => Set.mem_iUnion.mpr ⟨(u s,a s),rfl,rfl⟩
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun s hi hj => hij ?_
    exact Prod.ext (hi.1.symm.trans hj.1) (hi.2.symm.trans hj.2)
  have he (i : B × X) : Set.EqOn g (F i.1 i.2) (S i) := by
    intro s hs
    unfold g
    rw [hs.1,hs.2]
  have hi (i : B × X) : IntegrableOn g (S i) μ :=
    (integrableOn_congr_fun (he i) (hm _ _)).mpr (hf _ _).integrableOn
  have h := integral_iUnion_fintype (μ := μ) (f := g) (s := S)
    (fun i => hm _ _) hd hi
  rw [hall,setIntegral_univ,Fintype.sum_prod_type] at h
  refine h.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_)
  exact setIntegral_congr_fun (hm b x) (he (b,x))

theorem integral_publicMass [IsFiniteMeasure μ]
    (hm : ∀ b x, MeasurableSet (jointCell u a b x)) (g : B → ℝ) :
    (∫ s, g (u s) ∂μ) = ∑ b, publicMass μ u a b * g b := by
  refine (integral_jointCells μ u a hm (fun b _ _ => g b)
    (fun _ _ => integrable_const _)).trans ?_
  simp only [setIntegral_const,smul_eq_mul,publicMass,Finset.sum_mul]

def siteMass (π : B → V → D → ℝ) (b : B) (v : V) : ℝ := ∑ d, π b v d

def rowFraction (π : B → V → D → ℝ) (b : B) (v : V) (d : D) : ℝ :=
  π b v d / siteMass π b v

def jointMass (r : B → ℝ) (π : B → V → D → ℝ) (b : B) (v : V) : ℝ :=
  r b * siteMass π b v

variable (π : B → V → D → ℝ) (hπ : ∀ b v d, 0 ≤ π b v d)

include hπ in
omit [Fintype B] [Fintype V] in
theorem siteMass_nonneg (b : B) (v : V) : 0 ≤ siteMass π b v :=
  Finset.sum_nonneg fun d _ => hπ b v d

include hπ in
omit [Fintype B] [Fintype V] in
theorem siteMass_mul_rowFraction (b : B) (v : V) (d : D) :
    siteMass π b v * rowFraction π b v d = π b v d := by
  by_cases hz : siteMass π b v = 0
  · rw [hz,zero_mul]
    exact le_antisymm (hπ _ _ _) ((Finset.single_le_sum (f := π b v)
      (fun j _ => hπ b v j) (Finset.mem_univ d)).trans_eq hz)
  rw [rowFraction,mul_div_cancel₀ _ hz]

include hπ in
theorem atomic_row_law [IsFiniteMeasure μ]
    (hm : ∀ b x, MeasurableSet (jointCell u a b x))
    (ht : (∫ s, ∑ v, ∑ d, π (u s) v d ∂μ) ≤ 1)
    {β : ℝ} (hb : 0 ≤ β) (hc : ∀ b v d, rowFraction π b v d ≤ β) :
    RowLaw (jointMass (publicMass μ u a) π) (rowFraction π) β := by
  refine ⟨fun b v => mul_nonneg (publicMass_nonneg μ u a b) (siteMass_nonneg π hπ b v),
    ?_,fun b v d => div_nonneg (hπ b v d) (siteMass_nonneg π hπ b v),?_,hc,hb⟩
  · rw [integral_publicMass μ u a hm (fun b => ∑ v, ∑ d, π b v d)] at ht
    simpa only [jointMass,siteMass,Finset.mul_sum] using ht
  intro b v
  by_cases hz : siteMass π b v = 0
  · left
    rw [jointMass,hz,mul_zero]
  right
  simp only [rowFraction,← Finset.sum_div]
  exact div_self hz

include hπ in
omit [Fintype B] in
theorem atomic_pair_cover (r : B → ℝ) (hr : ∀ b, 0 ≤ r b)
    (ω : B → D → ℝ)
    (ho : ∀ b d j, d ≠ j → (∑ v, π b v d * rowFraction π b v j) ≤ ω b d)
    (b : B) (d j : D) (hne : d ≠ j) :
    pairMass (rowWeights (jointMass r π) (rowFraction π)) b d j ≤ r b * ω b d := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ho b d j hne) (hr b))
  rw [pairMass,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rowWeights,jointMass,mul_assoc (r b) (siteMass π b v),
    siteMass_mul_rowFraction π hπ,mul_assoc]

end SarnakK.Information
