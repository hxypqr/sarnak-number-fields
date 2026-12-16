module

public import SarnakK.MarkWaveBundle
public import SarnakK.MarkWaveGradedRows

/-!
# The uniform reduction to products of actual group paths

A presentation is used with the same realization for its target
profile and for every comparison problem. The witness presentation
bound may be smaller than the common comparison parameter.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {A : BallSupply K} {Ψ : Presentation → ℕ → Prop}
    {T : Finset Letter} {u : ℕ} {d : Grades}

abbrev Realizes (Ψ : Presentation → ℕ → Prop) :=
  ∀ p v, Ψ p v → Realization p

def Presented (Ψ : Presentation → ℕ → Prop) (T : Finset Letter) (u : ℕ) : Prop :=
  ∀ b ∈ T, Ψ b.data u

def profile (R : Realizes Ψ) (hT : Presented Ψ T u) : Grades := fun b =>
  if h : b ∈ T then (R b.data u (hT b h)).profile else fun _ => b.data.degree

theorem profile_eq (R : Realizes Ψ) (hT : Presented Ψ T u) {b : Letter} (h : b ∈ T) :
    profile R hT b = (R b.data u (hT b h)).profile := by simp [profile,h]

theorem profile_ge (R : Realizes Ψ) (hT : Presented Ψ T u) :
    ∀ b ∈ T, ∀ i, b.data.degree ≤ profile R hT b i := by
  intro b hb i
  rw [profile_eq R hT hb]
  exact (R b.data u _).degree_le i

def BundleRange (A : BallSupply K) (e : Coordinates K) (R : Realizes Ψ) : Prop :=
  ∀ (b : Letter) (u : ℕ) (hb : Ψ b.data u), 0 < b.data.dim →
    ∀ v : ℕ → ℕ, TowerBound v → (∀ n, 0 < v n) →
    ∃ t : ℕ → ℕ, TowerBound t ∧ ∀ n i : ℕ, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
        A.Cell i ξ (v n:ℝ)⁻¹ P → SideRange i h →
        ∀ {k m : ℕ}, k ≤ v n → ∀ {U : Finset Letter}, (∀ a ∈ U, SmallLetter a (v n)) →
        ∀ w, w ≤ v n → ∀ hU : Presented Ψ U w, ∀ z : Fin m → Witness e U,
        ∀ hm : 0 < m, m ≤ v n →
        ((Witness.productPath (fun a ha => R a.data w (hU a ha)) z hm).problem
          (GroupSignal.realization e b (R b.data u hb)) b.data.dim k P (2^i*h)).comparison
          (ratio K i) (v n:ℝ)⁻¹

variable {R : Realizes Ψ}

theorem BundleRange.graded (h : BundleRange A e R)
    {b : Letter} (hb : Ψ b.data u) (hd : d b = (R b.data u hb).profile)
    (hp : 0 < b.data.dim) : (Fibre.graded e d b).Range A e (Presented Ψ) := by
  intro v hv hv'
  obtain ⟨t,ht,hh⟩ := h b u hb hp v hv hv'
  refine ⟨t,ht,?_⟩
  rintro n i hi P _ ξ l hc hl k m hk U hU ⟨w,hw,hw'⟩ z hm hm'
  let M := fun a ha => R a.data w (hw' a ha)
  let Z := Witness.productPath M z hm
  let Y := GroupSignal.realization e b (R b.data u hb)
  have h₀ : ∀ d : ↥P, d.val ≠ 0 := by
    intro d he
    exact (hc.prime _ d.property).ne_zero (by rw [he]; simp)
  have hg := hh n i hi hc hl hk hU w hw hw' z hm hm'
  exact Fibre.comparison_of_signal (Witness.product_read M z hm (2^i*l))
    ((Fibre.graded_projection e (b := b) (R b.data u hb) hd).comparison
      ((Z.simulation Y b.data.dim k (2^i*l) h₀).comparison hg))

theorem BundleRange.rows (h : BundleRange A e R) (hT : Presented Ψ T u)
    (hp : RangeProbeOn A e (weightedWaves e T (profile R hT)) (Presented Ψ)) :
    RangeRows A e (weightedWaves e T (profile R hT)) :=
  graded_rows hp (fun b hb => h.graded (hT b hb) (profile_eq R hT hb))

theorem joint_rows (R : Realizes Ψ) (h : BundleRange A e R) (hT : Presented Ψ T u)
    (hp : ∀ d : Grades, (∀ b ∈ T, ∀ i, b.data.degree ≤ d b i) →
      RangeProbeOn A e (weightedWaves e T d) (Presented Ψ)) :
    ∃ d : Grades, (∀ b ∈ T, ∀ i, b.data.degree ≤ d b i) ∧ RangeRows A e (weightedWaves e T d) :=
  ⟨_,profile_ge R hT,h.rows hT (hp _ (profile_ge R hT))⟩

end SarnakK.PrimeTransfer.MarkWave
