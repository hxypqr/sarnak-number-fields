module

public import SarnakK.MarkWaveProbe
public import SarnakK.MarkWaveCompact
public import SarnakK.MarkWaveWeighted

/-!
# A finite list of target fibres

The reduction to a list uses no assumption on the degree profile.
One exceptional set for all target fibres is obtained by a finite
union. Repetitions are harmless.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {k N : ℕ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]
    {T U : Finset Letter} {τ ρ a : ℝ} {S : Set (𝓞 K → ℂ)}

structure Dictionary (S : Set (𝓞 K → ℂ)) where
  I : Type
  [finite : Fintype I]
  entry : I → Fibre K
  subset : ∀ i, (entry i).waves ⊆ S
  covers : ∀ f ∈ S, f = 0 ∨ ∃ i, f ∈ (entry i).waves

attribute [instance] Dictionary.finite

namespace Dictionary

variable (D : Dictionary S)

def price (τ a : ℝ) := τ / (8*a*((Fintype.card D.I:ℝ)+1))

omit [NumberField K] in
theorem price_pos (ht : 0 < τ) (ha : 1 ≤ a) : 0 < D.price τ a := by
  have ha' := zero_lt_one.trans_le ha
  unfold price
  positivity

omit [NumberField K] in
theorem price_cost (ht : 0 < τ) (ha : 1 ≤ a) :
    a*(Fintype.card D.I*D.price τ a) ≤ τ/8 ∧ D.price τ a ≤ τ/8 := by
  have ha' := zero_lt_one.trans_le ha
  have hp := D.price_pos ht ha
  have he : a * (((Fintype.card D.I:ℝ)+1)*D.price τ a) = τ/8 := by
    rw [price]
    field_simp
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hp.le) ha'.le,
    (le_mul_of_one_le_left hp.le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      (le_mul_of_one_le_left (by positivity) ha)⟩

theorem lift_rows (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (ht : 0 < τ) (hρ : 0 ≤ ρ) (ha : 1 ≤ a)
    (h : ∀ z : Fin (steps τ) → Witness e U, ∀ i,
      ((D.entry i).problem k P (Witness.track z (steps_pos τ) N)).comparison ρ (D.price τ a)) :
    LiftRows (cubeClasses e P N) (cutRows e S k P N) (cutWords e S k N)
      (latticeProbes e U N) τ ρ a := by
  intro z hz
  obtain ⟨y,hy⟩ := Witness.tuple (steps_pos τ) (fun i => (hz i).1)
  let w := Witness.track y (steps_pos τ) N
  obtain ⟨E,hE,hg⟩ := LiftProblem.simultaneous
    (family := fun i => (D.entry i).problem k P w) hρ (h y)
  obtain ⟨h₁,h₂⟩ := D.price_cost ht ha
  refine ⟨E,(mul_le_mul_of_nonneg_left hE (zero_le_one.trans ha)).trans h₁,?_⟩
  intro d r hr f hf
  obtain ⟨g,hg',B,hB⟩ := row_atom hp d r hf
  rcases D.covers g hg' with rfl|⟨i,hi⟩
  · refine ⟨0,Set.mem_insert _ _,?_⟩
    have hz' : f = 0 := funext fun v => by simp [hB]
    rw [hz',score_zero,score_zero,abs_zero,mul_zero,zero_add]
    exact mul_nonneg (by positivity) (size_nonneg ..)
  obtain ⟨b,hb,he⟩ := Fibre.score_lift (D.subset i) (steps_pos τ) hy (hg d r hr i) hi B hB
  exact ⟨b,Set.mem_insert_of_mem _ hb,he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) (size_nonneg ..)))⟩

end Dictionary

def Fibre.graded (e : Coordinates K) (d : Grades) (b : Letter) : Fibre K where
  X := Space b.data.dim
  paths := {x | GradedPath e (d b) x}
  read := b.F
  bounded := b.obs.unit
  rank := b.data.dim

def gradedDictionary (e : Coordinates K) (T : Finset Letter) (d : Grades) :
    Dictionary (weightedWaves e T d) where
  I := Option ↥T
  entry i := match i with
    | none => Fibre.constant K 1 norm_one.le
    | some b => Fibre.graded e d b.val
  subset := by
    rintro i f ⟨z,hz,g,⟨x,hx,rfl⟩,he⟩
    refine ⟨z,hz,_,?_,he⟩
    cases i with
    | none => exact Or.inr (Or.inl rfl)
    | some b => exact Or.inl (Set.mem_iUnion₂.mpr ⟨b.val,b.property,x,hx,rfl⟩)
  covers := by
    rintro g ⟨z,hz,f,hf,he⟩
    rcases hf with hf|h
    · obtain ⟨b,hb,x,hx,rfl⟩ := Set.mem_iUnion₂.mp hf
      exact Or.inr ⟨some ⟨b,hb⟩,z,hz,_,⟨x,hx,rfl⟩,he⟩
    rcases h with (rfl|rfl)
    · exact Or.inr ⟨none,z,hz,1,⟨fun _ => (),Set.mem_univ _,rfl⟩,he⟩
    exact Or.inl (funext fun x => by simp [he])

end SarnakK.PrimeTransfer.MarkWave
