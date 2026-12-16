module

public import SarnakK.HeckeBridgeParameters

/-!
# Operations on polynomial wave nets

Use the finer mesh at side h² to budget one error per factor. Decoding
always produces a member of the indicated family, including when a
factor is the zero wave.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def phaseHull (S : Set Test) : Set Test :=
  {f | ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ g ∈ S, ∀ x, f x = c*g x}

def waveProducts (S T : Set Test) : Set Test :=
  {f | ∃ g ∈ S, ∃ h ∈ T, ∀ x, f x = g x*h x}

variable {e : Coordinates K} {S T : Set (𝓞 K → ℂ)} {k l : ℕ}

theorem CubeCodes.single (e : Coordinates K) (f : Test) : CubeCodes e {f} 0 := by
  apply CubeCodes.of_names
  filter_upwards with h
  refine ⟨Unit,inferInstance,by simp,fun _ => (),?_⟩
  intro u v _ x _
  have hu : u.val = f := u.property.1
  have hv : v.val = f := v.property.1
  simp [hu,hv]

theorem product_mesh {a b c d : ℂ} {ε : ℝ}
    (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hac : ‖a-c‖ ≤ ε) (hbd : ‖b-d‖ ≤ ε) :
    ‖a*b-c*d‖ ≤ ε+ε := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hbd
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans hac

def phaseLetter {c : ℂ} (hc : ‖c‖ = 1) (w : AdmissibleTests S) :
    AdmissibleTests (phaseHull S) :=
  ⟨fun x => c*w.val x,⟨c,hc,w.val,w.property.1,fun _ => rfl⟩,fun x => by
    rw [norm_mul,hc,one_mul]
    exact w.property.2 x⟩

theorem CubeCodes.phase (hc : CubeCodes e S k) : CubeCodes e (phaseHull S) (6+2*k) := by
  have hg : Tendsto (fun n : ℕ => n^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hc.finer (show 2 ≠ (0:ℕ) by decide),hg.eventually phase_codes,
    eventually_ge_atTop 2] with h hh ht h₂
  obtain ⟨J,hJ,hcard,w,hw⟩ := hh
  obtain ⟨T,hunit,ht,hphase⟩ := ht
  let _ := hJ
  let g (i : ↥T × J) := phaseLetter (hunit i.1.val i.1.property) (w i.2)
  refine ⟨↥T × J,inferInstance,?_,g,?_⟩
  · rw [Fintype.card_prod,Fintype.card_coe,pow_add]
    rw [← pow_mul] at ht
    exact Nat.mul_le_mul ht hcard
  intro u
  obtain ⟨c,hc,f,hf,he⟩ := u.property.1
  have hu (x) : ‖f x‖ ≤ 1 := by
    have hb := u.property.2 x
    rwa [he,norm_mul,hc,one_mul] at hb
  obtain ⟨j,hj⟩ := hw ⟨_,hf,hu⟩
  obtain ⟨z,hz,hcz⟩ := hphase c hc
  rw [Nat.cast_pow] at hcz
  refine ⟨(⟨z,hz⟩,j),?_⟩
  intro x hx
  rw [he]
  exact (product_mesh hc.le ((w j).property.2 x) hcz (hj x hx)).trans (twice_mesh h₂)

def productLetter (g : AdmissibleTests S) (h : AdmissibleTests T) :
    AdmissibleTests (waveProducts S T) :=
  ⟨fun x => g.val x*h.val x,⟨_,g.property.1,_,h.property.1,fun _ => rfl⟩,fun x => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (g.property.2 x)).trans (h.property.2 x)⟩

theorem CubeCodes.product (hs : CubeCodes e S k) (ht : CubeCodes e T l)
    (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) (hv : ∀ f ∈ T, ∀ x, ‖f x‖ ≤ 1) :
    CubeCodes e (waveProducts S T) (2*k+2*l) := by
  filter_upwards [hs.finer (show 2 ≠ (0:ℕ) by decide),ht.finer (show 2 ≠ (0:ℕ) by decide),
    eventually_ge_atTop 2] with h ha hb h₂
  obtain ⟨I,hI,hcard,u,hu'⟩ := ha
  obtain ⟨J,hJ,hcard',v,hv'⟩ := hb
  let _ := hI
  let _ := hJ
  refine ⟨I × J,inferInstance,?_,fun z => productLetter (u z.1) (v z.2),?_⟩
  · rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul hcard hcard'
  intro w
  obtain ⟨f,hf,g,hg,he⟩ := w.property.1
  obtain ⟨i,hi⟩ := hu' ⟨_,hf,hu f hf⟩
  obtain ⟨j,hj⟩ := hv' ⟨_,hg,hv g hg⟩
  refine ⟨(i,j),?_⟩
  intro x hx
  rw [he]
  exact (product_mesh (hu f hf x) ((v j).property.2 x) (hi x hx) (hj x hx)).trans (twice_mesh h₂)

end SarnakK.PrimeTransfer
