module

public import SarnakK.DetectKRestore
public import SarnakK.DetectKShrink

/-! # Rank descent for compatible nonlinear rows with a uniform power bound -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {G : Type} [Group G] {C : Model G I} {S : Scheme C}
    {x y z : G} {a : I → ℤ} {w : I ⊕ I → ℤ} {f : ℕ → G}
    {D : Chart (S.V 1) (S.V 2) B H}

namespace Scheme
variable {ψ : G → ℂ} {n E R : ℕ}

def Ranked (s d c r n E : ℕ) :=
  ∀ B L : ℕ, 11 ≤ B → r+1 ≤ B → B^E ≤ L →
  ∀ {G I : Type} [Group G] [Fintype I] {C : Model G I} (S : Scheme C),
    Fintype.card I ≤ r → S.Weight s c B → Module.finrank ℝ (S.V 2) < n →
  ∀ f : ℕ → G, f ∈ S.F.poly.H 0 →
  ∀ ψ : G → ℂ, S.Observable d c B ψ → Large L B (ψ ∘ f) →
    S.Witness d L (B^E) f

theorem nonlinear_step (ih : Ranked s d c r n R)
    (hb : 11 ≤ B) (hr : r+1 ≤ B) (hl : B^(price d c r*(R+1)) ≤ L)
    (hi : Fintype.card I ≤ r) (hw : S.Weight s c B)
    (hrank : Module.finrank ℝ (S.V 2) < n+1) (hf : f ∈ S.F.poly.H 0)
    (h : S.Observable d c B ψ) (hh : Large L B (ψ ∘ f)) (ha : S.Nonlinear d L B f a) :
    S.Witness d L (B^(price d c r*(R+1)*(pullCost d+2))) f := by
  obtain ⟨A⟩ := correction ha hw hf
  let P := B^price d c r
  let M := P^(R+1)
  have hp : 0 < B := by omega
  have hP : B ≤ P := Nat.le_self_pow (by unfold price; omega) _
  have hM : P ≤ M := Nat.le_self_pow (by omega) _
  rw [pow_mul] at hl ⊢
  rw [pow_mul B _ (R+1)]
  obtain ⟨F⟩ := A.shrink hw h hf hh hb (hi.trans (by omega)) r (hM.trans hl)
  have hcut := (hw.cut hi ha.short ha.compatible).mono
    (Nat.pow_le_pow_right hp (by unfold price; omega : r+5 ≤ price d c r)) le_rfl
  have hsmall : Module.finrank ℝ (A.axis.compatible.cut.V 2) < n :=
    A.rank_drop.trans_le (Nat.le_of_lt_succ hrank)
  have hL : P^R ≤ F.N := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < P)
    rw [← pow_succ']
    exact hl.trans F.length
  have hres := ih P F.N (by omega) (by omega) hL _ hi hcut hsmall _ (A.restrict_poly hf _ _)
    _ F.observable F.large
  have hm : A.m ≤ M := (A.m_le (hi.trans (by omega))).trans
    ((Nat.pow_le_pow_right hp (by unfold price; omega : 3 ≤ price d c r)).trans hM)
  exact A.restore hf (by omega : 2 ≤ M) (hi.trans ((show r ≤ B by omega).trans (hP.trans hM))) (hP.trans hM) hm F.pos
    (F.bound.trans hM) F.origin F.npos (F.length.trans (Nat.mul_le_mul_right _ hM))
      (hres.mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ R)))

def rankCost (s d c r E : ℕ) := startCost s c r*E*price d c r*2*(pullCost d+2)

theorem start_pos (hc : 0 < c) (s r : ℕ) : 0 < startCost s c r :=
  Nat.mul_pos (tile_pos hc _ _) (Nat.succ_pos _)

theorem rank_pos (hc : 0 < c) (hE : 0 < E) (s d r : ℕ) :
    0 < rankCost s d c r E := by
  have := start_pos hc s r
  unfold rankCost price
  positivity

theorem rank_price (hR : 0 < R) (s d c r E : ℕ) :
    startCost s c r * E * (price d c r * (R+1) * (pullCost d+2)) ≤ R * rankCost s d c r E := by
  calc
    _ ≤ startCost s c r * E * (price d c r * (2*R) * (pullCost d+2)) := by
      gcongr
      omega
    _ = _ := by unfold rankCost; ring

set_option maxHeartbeats 500000 in
theorem ranked_step (hd : 0 < d) (hc : 0 < c) (hE : 0 < E) (h : Normal s d c r E)
    (hR : 0 < R) (ih : Ranked s d c r n R) :
    Ranked s d c r (n+1) (R*rankCost s d c r E) := by
  intro B L hb hr hl G I _ _ C S hi hw hrank f hf ψ hψ hh
  let T := B^startCost s c r
  let P := T^E
  have hp : 0 < B := by omega
  have ht : B ≤ T := Nat.le_self_pow (start_pos hc s r).ne' _
  have hP : T ≤ P := Nat.le_self_pow hE.ne' _
  have hQ : P^(price d c r*(R+1)*(pullCost d+2)) ≤ B^(R*rankCost s d c r E) := by
    unfold P T
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hp (by simpa only [mul_assoc] using rank_price hR s d c r E)
  have hQ' : P^(price d c r*(R+1)) ≤ P^(price d c r*(R+1)*(pullCost d+2)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hP' : P ≤ P^(price d c r*(R+1)) :=
    Nat.le_self_pow (by unfold price; positivity) _
  have hw' := hw.mono ht le_rfl
  obtain ⟨g,χ,hg,hg₀,hg₁,hχ,he,hres⟩ := normalize hw hψ hi (by omega) hd hf
  rw [he] at hh
  have hlarge := hh.raise hp ht
  apply hres
  rcases h T L (by omega) (by omega) (hP'.trans (hQ'.trans (hQ.trans hl))) S hi hw' g
      hg hg₀ hg₁ χ hχ hlarge with hgood|⟨a,ha⟩
  · exact hgood.mono (hP'.trans (hQ'.trans hQ))
  have hg' := nonlinear_step ih (by omega : 11 ≤ P) (by omega) (hQ'.trans (hQ.trans hl))
    hi (hw'.mono hP le_rfl) hrank hg (hχ.mono hP le_rfl (by omega))
    (hlarge.raise (by omega) hP) ha
  exact hg'.mono hQ

theorem uniform_of_branch (hd : 0 < d) (hc : 0 < c) (h : Branch s d c) : Uniform s d c := by
  obtain ⟨D,hD,ih⟩ := h
  refine ⟨fun r => rankCost s d c r (D r) ^ (r+1),⟨?_,?_⟩,?_⟩
  · intro u hu
    exact (((((start_tower s c hu).mul (hD.1 u hu)).mul (price_tower d c hu)).mul
      (TowerBound.const 2)).mul (TowerBound.const _)).variable_pow (hu.add (TowerBound.const 1))
  · intro r
    exact pow_pos (rank_pos hc (hD.2 r) s d r) _
  intro r
  have aux (n : ℕ) : Ranked s d c r n (rankCost s d c r (D r)^n) := by
    induction n with
    | zero =>
      intro B L hb hr hl G I _ _ C S hi hw hn
      omega
    | succ n hn =>
      rw [pow_succ]
      exact ranked_step hd hc (hD.2 r) (ih r) (pow_pos (rank_pos hc (hD.2 r) s d r) _) hn
  intro B L hb hr hl G I _ _ C S hi hw
  exact aux (r+1) B L hb hr hl S hi hw (Nat.lt_succ_of_le
    ((Submodule.finrank_le _).trans (by simpa using hi)))

theorem uniform (s d c : ℕ) (hc : 0 < c) : Uniform s d c := by
  induction d generalizing c with
  | zero => exact degree_zero s c
  | succ d ih =>
    apply uniform_of_branch (Nat.succ_pos d) hc
    by_cases hd : d = 0
    · subst d
      exact branch_one s c
    exact branch_succ (ih c hc) (strong_step (Nat.pos_of_ne_zero hd) (ih (c*2) (by positivity)))

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
