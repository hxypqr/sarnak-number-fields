module

public import SarnakK.DetectKTopSpectrum

/-! # The rank and degree induction statements and the linear branch -/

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
open AddCircle Vertical
local notation "𝕋" => AddCircle (1:ℝ)
variable {ψ : G → ℂ} {E : ℕ}

def Inverse (s d c r E : ℕ) :=
  ∀ B L : ℕ, 11 ≤ B → r+1 ≤ B → B^E ≤ L →
  ∀ {G I : Type} [Group G] [Fintype I] {C : Model G I} (S : Scheme C),
    Fintype.card I ≤ r → S.Weight s c B →
  ∀ f : ℕ → G, f ∈ S.F.poly.H 0 →
  ∀ ψ : G → ℂ, S.Observable d c B ψ → Large L B (ψ ∘ f) →
    S.Witness d L (B^E) f

def Uniform (s d c : ℕ) := ∃ D : ℕ → ℕ, Managed D ∧ ∀ r, Inverse s d c r (D r)

def Normal (s d c r E : ℕ) :=
  ∀ B L : ℕ, 11 ≤ B → r+1 ≤ B → B^E ≤ L →
  ∀ {G I : Type} [Group G] [Fintype I] {C : Model G I} (S : Scheme C),
    Fintype.card I ≤ r → S.Weight s c B →
  ∀ f : ℕ → G, f ∈ S.F.poly.H 0 → f 0 = 1 → ‖C.log (f 1)‖ ≤ (B:ℝ) →
  ∀ ψ : G → ℂ, S.Observable d c B ψ → Large L B (ψ ∘ f) →
    S.Alternative d L (B^E) f

def Branch (s d c : ℕ) := ∃ D : ℕ → ℕ, Managed D ∧ ∀ r, Normal s d c r (D r)

def VerticalStep (s d c r E : ℕ) :=
  ∀ B L : ℕ, 11 ≤ B → r+1 ≤ B → B^E ≤ L →
  ∀ {G I : Type} [Group G] [Fintype I] {C : Model G I} (S : Scheme C),
    Fintype.card I ≤ r → S.Weight s c B →
  ∀ f : ℕ → G, f ∈ S.F.poly.H 0 → f 0 = 1 → ‖C.log (f 1)‖ ≤ (B:ℝ) →
  ∀ ψ : G → ℂ, S.Observable d c B ψ → S.Strong d ψ → Large L B (ψ ∘ f) →
    S.Alternative d L (B^E) f

def StrongBranch (s d c : ℕ) :=
  ∃ D : ℕ → ℕ, Managed D ∧ ∀ r, VerticalStep s d c r (D r)

theorem Witness.raise (h : S.Witness d L B f) (hd : d ≤ s) : S.Witness s L B f := by
  obtain ⟨a,ha,hw,p,hp,he,hn⟩ := h
  exact ⟨a,ha,⟨hw.active,hw.add,(S.down (Nat.succ_le_succ hd)).trans hw.kill⟩,p,
    hp.trans hd,he,hn⟩

theorem Observable.trivial (h : S.Observable 0 c B ψ) (hx : x ∈ S.F.H 1) : ψ x = 0 := by
  obtain ⟨y,hy,z,hz,he⟩ := h.odd
  have hh := he _ hx
  rw [h.kernel _ hy _ hx] at hh
  by_contra hn
  exact hz ((mul_eq_right₀ hn).mp hh.symm)

theorem degree_zero (s c : ℕ) : Uniform s 0 c := by
  refine ⟨fun _ => 1,⟨fun _ _ => TowerBound.const _,fun _ => one_pos⟩,?_⟩
  intro r B L hb _ _ G I _ _ C S _ _ f hf ψ h hh
  have he : ψ ∘ f = 0 := funext fun n => h.trivial (S.start (Layers.value hf n))
  rw [he,Large,mean] at hh
  simp at hh
  omega

theorem shift_near {α : ℝ} {g : ℕ → ℂ} (hm : 0 < M) (hl : 0 < L)
    (hh : Large L M g) (hg : ∀ n, ‖g n‖ ≤ 1)
    (he : ∀ n, g (n+1) = fourier 1 (α:𝕋) * g n) : Near α ((2*M:ℕ)/(L:ℝ)) := by
  have ht := Periodic.telescope hl g hg
  simp only [he,← sub_one_mul,← Finset.mul_expect,norm_mul] at ht
  have ha : ‖(α:𝕋)‖ * (M:ℝ)⁻¹ ≤ 2/L :=
    (mul_le_mul (circle_norm_le _) hh (by positivity) (norm_nonneg _)).trans ht
  obtain ⟨t,he,he',_⟩ := circle_representative (α:𝕋)
  have hu : ((α-t:ℝ):𝕋) = 0 := by rw [coe_sub,he,sub_self]
  obtain ⟨n,hn⟩ := (coe_eq_zero_iff _).mp hu
  rw [zsmul_eq_mul,mul_one] at hn
  refine ⟨n,?_⟩
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  rw [show α - n = t by linarith only [hn],he',Nat.cast_mul,Nat.cast_ofNat]
  rw [← div_eq_mul_inv,div_le_iff₀ hp] at ha
  rwa [div_mul_eq_mul_div] at ha

theorem linear_relation (D : Chart (S.V 1) (S.V 2) B H) {k : D.S → ℤ}
    {χ : G → ℂ} (hq : 0 < q) (hm : 0 < M) (hl : 0 < L)
    (hf : f ∈ S.F.poly.H 0) (h₀ : f 0 = 1) (hχ : S.Observable 1 c B χ)
    (hh : Large L M (χ ∘ f)) (hk : Short.size M k)
    (he : ∀ v, S.Frequency χ (directions D q v) (k v)) :
    Relation L (2*M) (abscissa D q (f 1)) := by
  have hv (n : ℕ) := S.start (Layers.value hf n)
  have hn : k ≠ 0 := by
    intro hz
    subst k
    have h' := hχ.reduce D hq he
    have ht : χ ∘ f = 0 := funext fun n => h'.trivial (hv n)
    rw [ht,Large,mean] at hh
    simp at hh
    omega
  refine ⟨k,hn,fun i => by have := hk i; omega,shift_near hm hl hh (fun n => hχ.unit _ (hv n)) ?_⟩
  intro n
  refine Eq.trans ?_ (hχ.full_eigen D hq he (hv 1) _ (hv n))
  apply hχ.congr ((S.F.H _).mul_mem (hv 1) (hv n))
  have ht := Layers.telescope (Layers.mem_delta hf 1) n
  rw [show Layers.delta 1 f 0 = f 1 by simp [Layers.delta,Layers.shift,h₀]] at ht
  rw [mul_inv_rev,← mul_assoc]
  exact ht

def linearCost (c r : ℕ) := spectrumCost c r + c*r + (r+5)^r + 1

theorem branch_one (s c : ℕ) : Branch s 1 c := by
  refine ⟨fun r => linearCost c r * (1+4*r+3),⟨?_,?_⟩,?_⟩
  · intro u hu
    exact ((((spectrum_tower c hu).add ((TowerBound.const _).mul hu)).add
      ((hu.add (TowerBound.const _)).variable_pow hu)).add (TowerBound.const _)).mul
      (((TowerBound.const _).add ((TowerBound.const _).mul hu)).add (TowerBound.const _))
  · intro r
    unfold linearCost
    positivity
  intro r B L hb hr hl G I _ _ C S hi hw f hf h₀ _ ψ h hh
  have hB : 0 < B := by omega
  have hL := (pow_pos hB _).trans_le hl
  obtain ⟨D,q,hq,hq',k,χ,hk,hχ,hh',he⟩ := select_top hw h hf hL (by omega) hi one_pos hh
  have ht := linear_relation D hq (pow_pos hB _) hL hf h₀ hχ hh' hk he
  let T := B^linearCost c r
  have hT : B ≤ T := Nat.le_self_pow (by unfold linearCost; omega) _
  have hp : 2*B^spectrumCost c r ≤ T^1 := by
    rw [pow_one]
    refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ B)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hB (by unfold linearCost; omega)
  have hH : dualHeight r B ≤ T := Nat.pow_le_pow_right hB (by unfold linearCost; omega)
  have hq'' : q ≤ T := hq'.trans (Nat.pow_le_pow_right hB (by unfold linearCost; omega))
  rw [pow_mul]
  exact Or.inl ((line_witness hi hq one_pos hf h₀ (ht.mono hp)).mono
    (pull_bound (by omega : 2 ≤ T) (by omega : r ≤ T) hT hH hq''))

theorem branch_succ (h₁ : Uniform s d c) (h₂ : StrongBranch s (d+1) c) :
    Branch s (d+1) c := by
  obtain ⟨R,hR,ih⟩ := h₁
  obtain ⟨Q,hQ,hv⟩ := h₂
  refine ⟨fun r => spectrumCost c r*(R r+Q r),⟨?_,?_⟩,?_⟩
  · intro u hu
    exact (spectrum_tower c hu).mul ((hR.1 u hu).add (hQ.1 u hu))
  · intro r
    have := hR.2 r
    unfold spectrumCost
    positivity
  intro r B L hb hr hl G I _ _ C S hi hw f hf h₀ hsmall ψ h hh
  rw [pow_mul] at hl ⊢
  let M := B^spectrumCost c r
  have hm : B ≤ M := Nat.le_self_pow (by unfold spectrumCost; positivity) _
  have hp : 0 < M := by omega
  have hL := (pow_pos hp _).trans_le hl
  obtain ⟨D,q,hq,_,k,χ,_,hχ,hh',he⟩ := select_top hw h hf hL (by omega) hi (Nat.succ_pos _) hh
  have hw' := hw.mono hm le_rfl
  by_cases hn : k = 0
  · subst k
    have hle : M^R r ≤ M^(R r+Q r) := Nat.pow_le_pow_right hp (Nat.le_add_right _ _)
    have hwit := ih r M L (by omega) (by omega) (hle.trans hl) S hi hw' f hf χ
      ((hχ.reduce D hq he).mono hm le_rfl hp) hh'
    exact Or.inl ((hwit.raise (Nat.le_succ _)).mono hle)
  have hle : M^Q r ≤ M^(R r+Q r) := Nat.pow_le_pow_right hp (Nat.le_add_left _ _)
  exact (hv r M L (by omega) (by omega) (hle.trans hl) S hi hw' f hf h₀
    (hsmall.trans (Nat.cast_le.mpr hm)) χ (hχ.mono hm le_rfl hp)
    (hχ.strong D hq he hn) hh').mono hle

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
