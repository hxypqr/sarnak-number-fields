module

public import SarnakK.MixedKKaiStripSize
public import SarnakK.MixedKKaiWitness
public import SarnakK.KaiKFirstStrip

/-!
# From ideal rows to large integral strips with bounded multiplicative directions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def single (W : 𝓞 K → ℂ) (x _ : 𝓞 K) := W x
def paired (W : 𝓞 K → ℂ) (x y : 𝓞 K) := W x * conj (W y)

def Narrow (e : Coordinates K) (N : ℕ) (I : IdlK) (v : ℝ) (a : 𝓞 K) :=
  a ∈ centredBox e (idealRadius I / saving N v)

def StripOne (e : Coordinates K) (N : ℕ) (I : IdlK) (v L C : ℝ) (W : 𝓞 K → ℂ) :=
  (N:ℝ)^(1/4:ℝ) ≤ width N I ∧
    ∃ T a, Balanced L I T a ∧ Narrow e N I v a ∧
      LargeStrip e N I T a a C (saving N v) (single W)

def StripTwo (e : Coordinates K) (N : ℕ) (I : IdlK) (v L C : ℝ) (W : 𝓞 K → ℂ) :=
  splitAt K N < I.absNorm ∧ (N:ℝ)^(1/4:ℝ) ≤ width N I ∧
    ∃ T a, Balanced L I T a ∧ Narrow e N I v a ∧
      ∃ G : Finset IdlK, saving N v * weight I < (G.card:ℝ) ∧
      ∀ J ∈ G, ∃ b : 𝓞 K, b ≠ 0 ∧ J*T = Ideal.span {b} ∧ Narrow e N I v b ∧
        LargeStrip e N I T a b C (saving N v) (paired W)

def Family (δ : ℝ) (P : IdlK → Prop) :=
  ∃ D : ℕ, 0 < D ∧ ∃ F : Finset IdlK, δ * D < (F.card:ℝ) ∧
    ∀ I ∈ F, D ≤ I.absNorm ∧ I.absNorm < 2*D ∧ P I

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J T D : Ideal (𝓞 K)}
  {a b u ε : 𝓞 K} {E U : Finset (𝓞 K)} {L : ℝ} {j : ℕ}

omit [NumberField K] in
theorem single_bound (hW : ∀ x, ‖W x‖ ≤ 1) :
    ∀ x y, ‖single W x y‖ ≤ 1 := fun x _ => hW x

omit [NumberField K] in
theorem paired_bound (hW : ∀ x, ‖W x‖ ≤ 1) :
    ∀ x y, ‖paired W x y‖ ≤ 1 := by
  intro x y
  rw [paired,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hW y)).trans (hW x)

theorem weaker {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, saving N v ≤ saving N u := by
  filter_upwards [saving_gap hu huv] with N h
  exact h.trans (by linarith [saving_pos N u])

theorem LargeStrip.weaken {F : 𝓞 K → 𝓞 K → ℂ} {C u v : ℝ}
    (hs : LargeStrip e N I T a b C (saving N u) F) (hi : I ≠ 0)
    (hn : 0 < N) (h : saving N v ≤ saving N u) :
    LargeStrip e N I T a b C (saving N v) F := by
  obtain ⟨j,hj⟩ := hs
  exact ⟨j,(mul_le_mul_of_nonneg_right h (pow_nonneg (width_pos hn hi).le _)).trans_lt hj⟩

theorem strip_first (e : Coordinates K) {u v : ℝ} (hu : 0 < u) (hu' : u < 1)
    (huv : u < v) :
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ W : 𝓞 K → ℂ, (∀ x, ‖W x‖ ≤ 1) → FirstWitness e N W u →
        Family (saving N v) (fun I : IdlK => StripOne e N I v L C W) := by
  obtain ⟨L,hl,ha⟩ := exists_balanced e
  obtain ⟨C,hc,hex⟩ := first_expansion e hl
  refine ⟨L,C,hl,hc,?_⟩
  filter_upwards [strip_location e (zero_le_one.trans hc) (zero_lt_one.trans_le hl)
    hu hu' huv,first_width K,eventually_gt_atTop 0,weaker hu huv]
    with N hloc hwidth hn hv W hW h
  obtain ⟨j,_,D,hD,F,hF,hcard,hrow⟩ := h
  refine ⟨D,hD,F,(mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg D)).trans_lt hcard,
    fun I hi => ?_⟩
  obtain ⟨hi₁,hi₂,hi₃⟩ := hrow I hi
  have hi' := (mem_window.mp (hF hi)).1
  have hr := hwidth I (hF hi)
  obtain ⟨T,a,ha⟩ := ha I hi'
  have hs : LargeStrip e N I T a a C (saving N u) (single W) := by
    refine ⟨j/I.absNorm,?_⟩
    have h₀ := largeStrip_of_size hi' (saving_pos N u).le hi₃
    rw [hex N hn ha j W] at h₀
    rw [stripTest,width,← mul_div_assoc]
    exact h₀
  obtain ⟨S,hS,hsize,hv'⟩ := strip_card (single_bound hW) hs
  refine ⟨hi₁,hi₂,hr,T,a,ha,?_,hs.weaken hi' hn hv⟩
  exact hloc hi' hr ha.bound hS hsize a ha.mem
    (fun y hy => ⟨(hv' y hy).1,(hv' y hy).2.1⟩)

end SarnakK.PrimeClasses.Kai.Vaughan
