module

public import SarnakK.HeckeBridgeObservables

/-!
# Coordinate signals and finite observable lists

The trajectory may have arbitrary real coefficients, including a
constant term. Fixing a chart and a degree places no bound on the
size of those coefficients.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Malcev
open scoped Classical ComplexConjugate

variable {r : ℕ}

def Trajectory (d : ℕ) (x : ℤ → Space r) : Prop :=
  ∀ i, ∃ a : Fin (d+1) → ℝ, ∀ n : ℤ, x n i =
    ∑ j : Fin (d+1), a j * (n:ℝ)^j.val

structure Presentation where
  dim : ℕ
  chart : Chart dim
  degree : ℕ
  L : ℝ
  nonneg : 0 ≤ L

structure Letter where
  data : Presentation
  F : Space data.dim → ℂ
  obs : data.chart.Observable data.L F

def Letter.signals (b : Letter) : Set (ℤ → ℂ) :=
  {w | ∃ x : ℤ → Space b.data.dim, Trajectory b.data.degree x ∧ w = b.F ∘ x}

def signals (T : Finset Letter) : Set (ℤ → ℂ) := ⋃ b ∈ T, b.signals

theorem signals_unit {T : Finset Letter} {w : ℤ → ℂ} (hw : w ∈ signals T) :
    ∀ n, ‖w n‖ ≤ 1 := by
  obtain ⟨b,_,x,_,rfl⟩ := Set.mem_iUnion₂.mp hw
  exact fun n => b.obs.unit (x n)

theorem Chart.Observable.conjugate {A : Chart r} {L : ℝ} {F : Space r → ℂ}
    (hF : A.Observable L F) : A.Observable L (fun x => conj (F x)) := by
  refine ⟨fun x => (Complex.norm_conj _).trans_le (hF.unit x),
    fun i x m => congrArg (conj : ℂ → ℂ) (hF.period i x m),?_⟩
  intro x y
  rw [← map_sub,Complex.norm_conj]
  exact hF.lip x y

theorem Presentation.freeze (p : Presentation) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset Letter, ∀ F, p.chart.Observable p.L F →
      ∀ x : ℤ → Space p.dim, Trajectory p.degree x →
      ∃ w ∈ signals T, ∀ n, ‖conj (F (x n)) - w n‖ ≤ ε := by
  obtain ⟨E,hE,h⟩ := p.chart.finite_observables p.nonneg hε
  let b (i : ↥E) : Letter := ⟨p,i.val,hE _ i.property⟩
  refine ⟨Finset.univ.image b,?_⟩
  intro F hF x hx
  obtain ⟨G,hG,hg⟩ := h _ hF.conjugate
  let i : ↥E := ⟨G,hG⟩
  refine ⟨G ∘ x,Set.mem_iUnion₂.mpr ⟨b i,Finset.mem_image_of_mem b (Finset.mem_univ i),?_⟩,
    fun n => hg (x n)⟩
  exact ⟨x,hx,rfl⟩

theorem freeze (Γ : Finset Presentation) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset Letter, ∀ p ∈ Γ, ∀ F, p.chart.Observable p.L F →
      ∀ x : ℤ → Space p.dim, Trajectory p.degree x →
      ∃ w ∈ signals T, ∀ n, ‖conj (F (x n)) - w n‖ ≤ ε := by
  choose t ht using fun p : Presentation => p.freeze hε
  refine ⟨Γ.biUnion t,?_⟩
  intro p hp F hF x hx
  obtain ⟨w,hw,h⟩ := ht p F hF x hx
  obtain ⟨b,hb,hb'⟩ := Set.mem_iUnion₂.mp hw
  exact ⟨w,Set.mem_iUnion₂.mpr ⟨b,Finset.mem_biUnion.mpr ⟨p,hp,hb⟩,hb'⟩,h⟩

end SarnakK.Malcev
