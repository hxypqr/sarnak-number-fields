module

public import SarnakK.DetectKStage

/-! # A genuine decrease in rank from one resonant character -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


def combineCost (s r : ℕ) := r+5+moveCost s*(1+2*s+(1+s+1))

theorem combine_tower {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => combineCost s (u n)) :=
  (hu.add (TowerBound.const 5)).add (TowerBound.const _)

set_option maxHeartbeats 1000000 in
theorem Stage.drop (T : Stage A L B g) (h : Control A B) (hr : Fintype.card X.I ≤ r)
    (hL : 0 < L) (hk : T.U.Character k) (hb : Short.size B k)
    (D : Direction T.U k d B)
    (hp : (Terms.monomials e d).Spans (fun t => χ A k (T.f t)))
    (hs : Weyl.Split e d L B (fun t => χ A k (T.f t))) :
    ∃ T' : Stage A L (B^combineCost s r) g, T'.U.rank < T.U.rank := by
  obtain ⟨q,hq,hq',R,hR,hz,hh,hS⟩ := hs
  let S := (fun t => χ A k (T.f t))-R
  have h₀ : S 0 = 0 := by simp [S,T.main_zero,hz,Slice.zero]
  have hsp : (Terms.monomials e d).Spans S := minus_spans hp hR
  let u := D.move ∘ S
  let v := D.move ∘ R
  have hu : u ∈ X.paths := D.move_path hsp
  have hv : v ∈ X.paths := D.move_path hR
  have hu₀ : u 0 = 1 := by rw [show u 0 = D.move (S 0) from rfl,h₀,D.move_zero]
  have hv₀ : v 0 = 1 := by rw [show v 0 = D.move (R 0) from rfl,hz,D.move_zero]
  let f := u⁻¹ * T.f * v⁻¹
  have hf : f ∈ X.paths := X.paths.mul_mem (X.paths.mul_mem (X.paths.inv_mem hu) T.main)
    (X.paths.inv_mem hv)
  have he (t : 𝓞 K) : f t ∈ hk.next.H :=
    D.correction hk (T.member t) (sub_add_cancel _ _).symm
  have h₁ : B ≤ B^moveCost s := Nat.le_self_pow (move_pos s).ne' _
  have hl : Smooth X L (B^combineCost s r) (T.ε*u) := by
    refine (Smooth.product (h.mono h₁) (T.smooth.mono h₁) (D.smooth h hL hS h₀)).mono ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right h.pos
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
  have hw : PeriodicPath X (B^combineCost s r) (v*T.γ) := by
    refine (PeriodicPath.product (h.mono h₁) (D.periodic h hb hq hq' hh)
      (T.periodic.mono h₁)).mono ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right h.pos
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
  have ht := (hk.short T.short hr h.two hb).mono
    (Nat.pow_le_pow_right h.pos (show r+5 ≤ combineCost s r from Nat.le_add_right _ _))
  refine ⟨⟨hk.next,ht,T.ε*u,f,v*T.γ,X.paths.mul_mem T.left hu,hf,X.paths.mul_mem hv T.right,
    by simp [T.left_zero,hu₀],by simp [f,T.main_zero,hu₀,hv₀],by simp [T.right_zero,hv₀],
    hl,hw,he,?_⟩,hk.rank_lt⟩
  intro t
  rw [T.recover]
  simp only [f,Pi.mul_apply,Pi.inv_apply]
  group

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
