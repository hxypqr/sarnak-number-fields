module

public import SarnakK.DetectKTensorLip

/-! # Addition of smooth plus rational decompositions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}


variable {g : 𝓞 K → ℝ} {D : ℕ}

theorem Regular.mono {U V : ℝ} (hf : Regular e L U f) (h : U ≤ V) :
    Regular e L V f := fun x y hx hy =>
  (hf x y hx hy).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem Regular.add {U V : ℝ} (hf : Regular e L U f) (hg : Regular e L V g) :
    Regular e L (U+V) (f+g) := by
  intro x y hx hy
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg L)).trans ?_
  rw [mul_add]
  exact add_le_add (hf x y hx hy) (hg x y hx hy)

theorem Rational.add {p : ℕ} (hf : Rational q f) (hg : Rational p g) :
    Rational (q*p) (f+g) := by
  intro m x y he
  exact ((hf he).enlarge (dvd_mul_right q p)).add ((hg he).enlarge (dvd_mul_left p q))

def Split (e : Coordinates K) (d L B : ℕ) (f : 𝓞 K → ℝ) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∃ R : 𝓞 K → ℝ,
    (Terms.monomials e d).Spans R ∧ R 0 = 0 ∧ Rational q R ∧ Regular e L B (f-R)

theorem Split.mono (h : Split e d L B f) (hBD : B ≤ D) : Split e d L D f := by
  obtain ⟨q,hq,hq',R,hR,hz,hr,hs⟩ := h
  exact ⟨q,hq,hq'.trans hBD,R,hR,hz,hr,hs.mono (Nat.cast_le.mpr hBD)⟩

theorem Split.zero (e : Coordinates K) (d L : ℕ) : Split e d L 1 0 := by
  refine ⟨1,one_pos,le_rfl,0,Terms.monomial_constant _ _ _,rfl,?_,?_⟩
  · intro m x y _
    exact Cong.zero
  intro x y _ _
  simp

theorem Split.add (hf : Split e d L B f) (hg : Split e d L D g) :
    Split e d L (B*D+(B+D)) (f+g) := by
  obtain ⟨q,hq,hq',R,hR,hz,hr,hs⟩ := hf
  obtain ⟨p,hp,hp',S,hS,hz',hr',hs'⟩ := hg
  refine ⟨q*p,by positivity,(Nat.mul_le_mul hq' hp').trans (Nat.le_add_right _ _),R+S,
    hR.plus hS,by rw [Pi.add_apply,hz,hz',zero_add],hr.add hr',?_⟩
  rw [add_sub_add_comm]
  exact (hs.add hs').mono (by rw [Nat.cast_add,Nat.cast_add]; exact le_add_of_nonneg_left (by positivity))

def splitCost (e : Coordinates K) (j B : ℕ) :=
  B^(points e j).card*j.factorial + dK^j * (j*2^j*(2^j*B^((points e j).card+1)))

theorem split_form (hj : 0 < j) (hjd : j ≤ d) (hf : Form e j f)
    (hL : 0 < L) (hit : ∀ t ∈ points e j, Bound L j B (f t)) :
    Split e d L (splitCost e j B) f := by
  obtain ⟨q,hq,hq',hh⟩ := joint (points e j) (fun _ => j) f hit
  obtain ⟨a,b,rfl,hb,he⟩ := extract hf hq hL hh
  refine ⟨q*j.factorial,by positivity,(Nat.mul_le_mul_right _ hq').trans (Nat.le_add_right _ _),
    diag e b,(diag_form e b).1.raise hjd,?_,rational_diag e hb,(diag_lip hL he).mono ?_⟩
  · simpa [zero_pow hj.ne'] using (diag_form e b).2 0 0
  unfold splitCost
  push_cast
  exact le_add_of_nonneg_left (by positivity)

end SarnakK.PrimeTransfer.MarkWave.Weyl
