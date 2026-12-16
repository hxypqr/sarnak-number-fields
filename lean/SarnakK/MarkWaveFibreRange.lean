module

public import SarnakK.MarkWaveDictionary

/-!
# A common tower-bounded threshold for all target fibres
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {A : BallSupply K} {G : Fibre K} {Φ : Finset Letter → ℕ → Prop}
    {S : Set (𝓞 K → ℂ)}

def Fibre.At (G : Fibre K) (A : BallSupply K) (e : Coordinates K)
    (Φ : Finset Letter → ℕ → Prop) (v i : ℕ) : Prop :=
  ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
    A.Cell i ξ (v : ℝ)⁻¹ P → SideRange i h →
    ∀ {k m : ℕ}, k ≤ v → ∀ {U : Finset Letter}, (∀ a ∈ U, SmallLetter a v) →
    (∃ w ≤ v, Φ U w) → ∀ (z : Fin m → Witness e U) (hm : 0 < m), m ≤ v →
    (G.problem k P (Witness.track z hm (2^i*h))).comparison (ratio K i) (v:ℝ)⁻¹

def Fibre.Range (G : Fibre K) (A : BallSupply K) (e : Coordinates K)
    (Φ : Finset Letter → ℕ → Prop) : Prop :=
  ∀ v : ℕ → ℕ, TowerBound v → (∀ n, 0 < v n) →
    ∃ t : ℕ → ℕ, TowerBound t ∧ ∀ n i : ℕ, t n ≤ i → G.At A e Φ (v n) i

theorem Fibre.singleton_range [Subsingleton G.X] (h : G.paths.Nonempty) :
    G.Range A e Φ := by
  intro v hv hp
  obtain ⟨t,ht,hb⟩ := base_range e A (hv.add (TowerBound.const 4)) (fun _ => by omega)
  refine ⟨t,ht,?_⟩
  intro n i hi P _ ξ l hc hl k m hk U _ _ z hm _
  apply LiftComparison.weaken _
    (inv_anti₀ (Nat.cast_pos.mpr (hp n)) (Nat.cast_le.mpr (Nat.le_add_right (v n) 4)))
  exact BaseCase.singleton (w := Witness.track z hm (2^i*l)) (G := G) (hb n i hi hc hl)
    (complex_control (Witness.track z hm (2^i*l)).bounded)
    (complex_control G.bounded) (by omega) (by omega) (by omega) (by omega) h

theorem Fibre.letter_range {b : Letter} :
    (Fibre.letter e b).Range A e Φ ↔ LetterRangeWhere A e b Φ := Iff.rfl

theorem Fibre.graded_zero {b : Letter} (d : Grades) (h : b.data.dim = 0) :
    (Fibre.graded e d b).Range A e Φ := by
  let _ : IsEmpty (Fin b.data.dim) := by rw [h]; infer_instance
  let _ : Subsingleton (Fibre.graded e d b).X :=
    ⟨fun x y => funext fun l => isEmptyElim l⟩
  exact singleton_range ⟨fun _ => (0 : Space b.data.dim),fun l => isEmptyElim l⟩

theorem Dictionary.threshold (D : Dictionary S)
    (h : ∀ i, (D.entry i).Range A e Φ)
    {v : ℕ → ℕ} (hv : TowerBound v) (hp : ∀ n, 0 < v n) :
    ∃ t : ℕ → ℕ, TowerBound t ∧ ∀ n i : ℕ, t n ≤ i → ∀ j, (D.entry j).At A e Φ (v n) i := by
  suffices hs : ∀ J : Finset D.I, ∃ t : ℕ → ℕ, TowerBound t ∧
      ∀ n i : ℕ, t n ≤ i → ∀ j ∈ J, (D.entry j).At A e Φ (v n) i by
    obtain ⟨t,ht,hs'⟩ := hs Finset.univ
    exact ⟨t,ht,fun n i hi j => hs' n i hi j (Finset.mem_univ j)⟩
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨_,TowerBound.const 0,fun _ _ _ j hj => (Finset.notMem_empty j hj).elim⟩
  | @insert j J _ ih =>
    obtain ⟨t,ht,ht'⟩ := ih
    obtain ⟨g,hg,hg'⟩ := h j v hv hp
    refine ⟨_,ht.maximum hg,?_⟩
    intro n i hi a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hg' n i ((le_max_right ..).trans hi)
    exact ht' n i ((le_max_left ..).trans hi) a ha

end SarnakK.PrimeTransfer.MarkWave
