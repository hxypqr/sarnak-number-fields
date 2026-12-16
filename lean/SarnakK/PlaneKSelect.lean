module

public import SarnakK.PlaneKVertex

/-!
# Vertical data with a lower bound at every vertex
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open MarkGraph OrdinaryLaw Filter Malcev

def SelectedVertical (e : Coordinates K) (f : 𝓞 K → ℂ)
    (L X H β c : ℝ) (r s D t F : ℕ) : Prop :=
  ∃ (p : Presentation) (M : Realization p), p.dim = r+1 ∧ NilSize M s D ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H β c k ∧
    ∃ (ψ : ι → 𝓞 K → ℂ) (Z : ι → Space p.dim → ℂ)
      (g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ),
      WindowPeriod ψ D ∧ (∀ j, p.chart.Observable p.L (Z j)) ∧
      (∀ j i, (g j i).totalDegree ≤ s) ∧
      (∀ j, ∀ w : HorizontalForm M t F, ∀ d : ℕ, 0 < d → d ≤ F →
        ¬Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) d F) ∧
      ∃ j : Fin p.dim, (∀ i, i ≤ j) ∧ SingleCenter M j ∧
      ∃ l : ℤ, l ≠ 0 ∧ l.natAbs ≤ D ∧
      (∀ i x t, Z i (M.law.coord (x*M.law.axis j t)) =
        fourier l (t : AddCircle (1:ℝ)) * Z i (M.law.coord x)) ∧
      (∀ i, H^dK/(D:ℝ)^2 ≤ vertexWeight I L X f ψ
        (fun j n => Z j (coords (g j) (rawTime e n))) i) ∧
      X^dK/(2*D) ≤ windowTotal I L X f ψ (fun j n => Z j (coords (g j) (rawTime e n)))

set_option maxHeartbeats 1400000 in
theorem select_vertical (e : Coordinates K) {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J : ℕ)
    {L β c : ℝ} (hL : 1 < L) (_hβ : 0 < β) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ}, MarkedWindow a b B J i u H X → i+1 ≤ D →
      ∀ {f : 𝓞 K → ℂ} {r s t q : ℕ}, VerticalFamily e f L X H β c r s D t (D^(2*q)) →
        SelectedVertical e f L X H β c r s (D^2) t ((D^2)^q) := by
  obtain ⟨C,_,hp⟩ := vertex_packing e hL hc B J
  have hl := eventually_indices ha hb B J (eventually_ge_atTop (0:ℕ))
    (eventually_ge_atTop (0:ℕ)) ((eventually_ge_atTop 2).and
      (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop (4*C))))
  filter_upwards [hp,hl,eventually_ge_atTop (0:ℝ)] with X hpack hidx hx
  intro i u H D w hi f r s t q hv
  rw [pow_mul] at hv
  obtain ⟨p,M,hr,hM,ι,hι,x,I,k,hk,hw,ψ,Z,g,hψ,hZ,hg,hno,j,hj,hsc,l,h₀,hl',hz,ht⟩ := hv
  obtain ⟨_,_,hd,hC⟩ := hidx w D hi
  have hd' : D ≤ D^2 := Nat.le_self_pow (by decide) D
  let F := fun j n => Z j (coords (g j) (rawTime e n))
  obtain ⟨S,hS,ht'⟩ := select_weights hx (Nat.cast_nonneg H) hd hC (hpack w hw)
    (vertexWeight I L X f ψ F) ht
  let a : ↥S → ι := Subtype.val
  refine ⟨p,M,hr,hM.mono le_rfl hd',↥S,inferInstance,x ∘ a,I ∘ a,k,hk.trans hd',
    hw.restrict a Subtype.val_injective,ψ ∘ a,Z ∘ a,g ∘ a,(hψ.raise hd').restrict a,
    fun j => hZ (a j),fun j => hg (a j),fun j => hno (a j),j,hj,hsc,l,h₀,hl'.trans hd',
    fun j => hz (a j),hS,ht'⟩

end SarnakK.PrimeTransfer.ArchPeriod
