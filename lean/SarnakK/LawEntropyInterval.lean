module

public import SarnakK.LawEntropySplit

/-!
# The actual prefix and suffix of a run use consecutive physical slots

The arbitrary nesting of the index types is eliminated. Probabilities,
weights, periods and the multiplicative site scale are transported to
the same flattened interval.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField Hecke CellLaw EntropyScale EntropyGrid
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ} {B : Chain P G u}
    {e : Coordinates K} {R : ℕ → ℝ} {U : Ultrafilter ℕ} {Z : EntropyState e R U}
    {M g : ℝ} {n : ℕ} {F : EntropyRun Z (B.plan M g) n}
    {φ : ℕ → EntropyState e R U → ℝ} (h : F.Scales φ)

theorem EntropyLayout.scales_refl (H : EntropyHistory e R U) (ψ : EntropyState e R U → ℝ) :
    (EntropyLayout.refl H).Scales ψ ψ := by
  intro i b
  have hs : (EntropyLayout.refl H).slots.spanSize b = 1 :=
    Finset.prod_eq_one fun j _ => nomatch j
  rw [hs,mul_one]
  rfl

include h

set_option maxHeartbeats 4000000 in
theorem EntropyRun.Scales.interval (a m : ℕ) (ha : a ≤ m) (hm : m ≤ n) :
    ∃ D : EntropyLayout (F.schedule.history a) (F.schedule.history m),
      D.Resolves ∧ D.Scales (φ a) (φ m) ∧
        D.slots = B.block (a*width u) ((m-a)*width u) := by
  induction m,ha using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,zero_mul]
    let D := EntropyLayout.refl (F.schedule.history a)
    let r := SlotMap.nil (B.block (a*width u) 0)
    exact ⟨D.relabel r,D.relabel_resolves r (EntropyLayout.resolves_refl _),
      D.relabel_scales r (EntropyLayout.scales_refl _ _),rfl⟩
  | succ j hj ih =>
    have hjn : j < n := hm
    obtain ⟨D,hd,hs,hb⟩ := ih hjn.le
    obtain ⟨E,he,ht,hc⟩ := h.one j hjn
    have r : Nonempty (SlotMap (B.block (a*width u) ((j+1-a)*width u)) (D.trans E).slots) := by
      change Nonempty (SlotMap _ (D.slots.concat E.slots))
      rw [hb,hc,show j+1-a = j-a+1 by omega,Nat.succ_mul]
      have heq : a*width u + (j-a)*width u = j*width u := by
        rw [← Nat.add_mul,Nat.add_sub_of_le hj]
      have f := B.split (a*width u) ((j-a)*width u) (width u)
      rw [heq] at f
      exact ⟨f⟩
    obtain ⟨r⟩ := r
    exact ⟨(D.trans E).relabel r,(D.trans E).relabel_resolves r (hd.trans he),
      (D.trans E).relabel_scales r (hs.trans ht),rfl⟩

theorem EntropyRun.Scales.prefix (m : ℕ) (hm : m ≤ n) :
    ∃ D : EntropyLayout (EntropyHistory.start Z) (F.schedule.history m),
      D.Resolves ∧ D.Scales (φ 0) (φ m) ∧ D.slots = B.block 0 (m*width u) := by
  have h₁ := h.interval 0 m (Nat.zero_le _) hm
  rw [F.start,zero_mul,Nat.sub_zero] at h₁
  exact h₁

end SarnakK.OrdinaryLaw
