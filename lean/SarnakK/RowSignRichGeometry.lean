module

public import SarnakK.RowSignScales
public import SarnakK.RowSignValid

/-!
# Embedding the physical overlap graph in the polynomial comparison setup
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open PrimeTransfer PrimeTransfer.ArchPeriod PrimeTransfer.MarkGraph Hecke Filter OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {I P : Finset (𝓞 K)} {G F : Arcs I P} {f : ↥I → 𝓞 K → ℂ}
    {H Q N D r : ℕ} {L X R C M α θ C₀ : ℝ} {A : Stage e r}
local notation "dK" => Module.finrank ℚ K

def volumeScale (C M α : ℝ) : ℝ := C + α/M + 1

structure Ceiling (K : Type) [Field K] [NumberField K] (D : ℕ) (L X R C M α C₀ : ℝ) : Prop where
  start : 1000 ≤ (D:ℝ)
  dimension : (Module.finrank ℚ K:ℝ) ≤ D
  band : C₀ ≤ D
  near : 1+4*C₀*R ≤ D
  horizontal : 128*M/α ≤ D
  spectral : volumeScale C M α / α * M ≤ D
  outer : C₀*L ≤ X
  one : 1 ≤ X

theorem ceiling (K : Type) [Field K] [NumberField K] (a b B J : ℕ) (hb : 1 < b)
    (L R C M α C₀ : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ}, MarkedWindow a b B J i u H X →
      i+1 ≤ D → Ceiling K D L X R C M α C₀ := by
  have hi (z : ℝ) : ∀ᶠ i : ℕ in atTop, z ≤ (i:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z)
  have hh : ∀ᶠ i : ℕ in atTop, 1000 ≤ (i:ℝ) ∧ (Module.finrank ℚ K:ℝ) ≤ i ∧ C₀ ≤ i ∧
      1+4*C₀*R ≤ i ∧ 128*M/α ≤ i ∧ volumeScale C M α/α*M ≤ i :=
    (hi _).and ((hi _).and ((hi _).and ((hi _).and ((hi _).and (hi _)))))
  filter_upwards [window_late a b B J hb hh (Eventually.of_forall (fun _ : ℕ => True.intro)),
    eventually_ge_atTop (C₀*L),eventually_ge_atTop (1:ℝ)] with X h h₁ h₂
  intro i u H D hw hd
  obtain ⟨h₀,hk,hc,hn,hb',hs⟩ := (h hw).1
  have hf := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_succ_le hd)
  exact ⟨h₀.trans hf,hk.trans hf,hc.trans hf,hn.trans hf,hb'.trans hf,hs.trans hf,h₁,h₂⟩

theorem geometric_setup (rich : Rich I P F f H Q N L X R C θ)
    (hsub : G ⊆ F) (hs : A.h = (H:ℝ)) (hn : 0 < N) (hH : 0 < H)
    (hL : 0 < L) (hR : 0 < R) (band : Band e P Q C₀)
    (hx : 1 ≤ X) (hx' : C₀*L ≤ X) {m : ℕ} (hm : 2 ≤ m) :
    (∃ n : ℕ, A.h = (n:ℝ) ∧ SeparatedCentres I n) ∧
      NearGraph A G Q (1+4*C₀*R) ∧ (∀ x ∈ I, ‖rawTime e x‖ ≤ X^m*A.h) := by
  have hc := band.one
  have h₁ : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  refine ⟨⟨H,hs,?_⟩,?_,?_⟩
  · intro x h y h' hh
    obtain ⟨φ,hφ⟩ := rich.apart _ h _ h' hh
    exact ⟨φ,(by exact_mod_cast Nat.le_mul_of_pos_left H hn : (H:ℝ) ≤ (↑(N*H:ℕ):ℝ)).trans hφ⟩
  · intro a ha
    refine (band.near _ _ _ _ (by positivity) (rich.near a (hsub ha))).trans ?_
    rw [hs]
    linarith only [show 0 ≤ (Q:ℝ)*H by positivity]
  intro x hx₀
  have h := band.coord (L*X) (by positivity) x
    (fun φ => (mem_annulus.mp (rich.centre hx₀) φ).2)
  rw [← mul_assoc] at h
  rw [hs]
  refine h.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) h₁))
  exact (mul_le_mul_of_nonneg_right hx' (zero_le_one.trans hx)).trans
    ((sq X).symm.le.trans (pow_le_pow_right₀ hx hm))

theorem spectral_volume (rich : Rich I P F f H Q N L X R C θ)
    (hH : 0 < H) (hx : 0 < X) (hc : 0 < C) (ha : 0 < α) (hm : 0 < M) :
    let Y := (X/(H:ℝ))^dK
    let V := volumeScale C M α * Y
    (I.card:ℝ) ≤ V ∧ Y ≤ V ∧ 1 ≤ V/(α*Y)*M ∧ V/(α*Y)*M = volumeScale C M α/α*M := by
  intro Y V
  have hy : 0 < Y := by unfold Y; positivity
  have hi : (I.card:ℝ) ≤ C*Y := by
    unfold Y
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact rich.pack
  have he : V/(α*Y)*M = volumeScale C M α/α*M := by unfold V; field_simp
  refine ⟨hi.trans (mul_le_mul_of_nonneg_right ?_ hy.le),le_mul_of_one_le_left hy.le ?_,?_,he⟩
  · unfold volumeScale
    linarith only [show 0 < α/M by positivity]
  · exact le_add_of_nonneg_left (by positivity)
  rw [he,div_mul_eq_mul_div,le_div_iff₀ ha,one_mul,← div_le_iff₀ hm]
  unfold volumeScale
  linarith

end SarnakK.SimLift
