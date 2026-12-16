module

public import SarnakK.LawEntropyPacket
public import SarnakK.LawEntropyResolved

/-!
# A schedule constructed by induction from locally available rows

The predicate P tracks geometric hypotheses needed at the next
transition, such as the site shape and the accumulated period.
The numerical rate is propagated separately inside the induction.
The schedule can branch on all old data but shares the same slots at
a given level. No full path or intermediate dictionary is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U} {n : ℕ}

structure EntropyPlan (K : Type) [Field K] where
  slots : ℕ → EntropySlots K
  M₀ : ℝ
  g₀ : ℝ
  D : ℕ → ℝ
  T : ℕ → ℝ
  η : ℕ → ℝ

namespace EntropyPlan

variable (B : EntropyPlan K)

omit [NumberField K]

def cap (j : ℕ) := B.M₀ * ∏ i ∈ Finset.range j, (B.T i)^2

def g (j : ℕ) := B.g₀ * (13/10:ℝ)^j

def factor (j : ℕ) := max 1 (Real.sqrt (B.η j))

def cost (j : ℕ) :=
  let X := B.slots j
  Real.sqrt (B.η j) * Real.sqrt (4 * Real.sqrt (12 * ∑ s, (X.v s)⁻¹)) +
    infoCharge (B.g j) (Fintype.card X.S)

theorem cap_succ (j : ℕ) : B.cap (j+1) = B.cap j * (B.T j)^2 := by
  rw [cap,cap,Finset.prod_range_succ,mul_assoc]

theorem g_succ (j : ℕ) : B.g (j+1) = nextRate (B.g j) := by
  rw [g,g,pow_succ,nextRate]
  ring

theorem cost_nonneg (j : ℕ) : 0 ≤ B.cost j :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (infoCharge_nonneg _ _)

end EntropyPlan

structure EntropyRun (A : EntropyState e R U) (B : EntropyPlan K) (n : ℕ) where
  P : ℕ → EntropyState e R U → Prop
  init : P 0 A
  initial : A.Rate B.M₀ B.g₀
  step : ∀ j < n, ∀ G, P j G → ∀ h : G.Rate (B.cap j) (B.g j),
    {L : EntropyPacket G (B.slots j) (B.cap j) (B.g j) (B.D j) (B.T j) (B.η j) //
      ∀ b, P (j+1) ((L.layer h).child b)}

namespace EntropyRun

variable {B : EntropyPlan K} (F : EntropyRun A B n)

abbrev Level (j : ℕ) := {H : EntropyHistory e R U // j ≤ n → ∀ i,
  F.P j (H.state i) ∧ (H.state i).Rate (B.cap j) (B.g j)}

def first : F.Level 0 := ⟨EntropyHistory.start A,fun _ _ =>
  ⟨F.init,by change A.Rate (B.cap 0) (B.g 0); simpa [EntropyPlan.cap,EntropyPlan.g] using F.initial⟩⟩

variable {j : ℕ} (H : F.Level j) (hj : j < n)

def packets (i : H.val.Index) :=
  (F.step j hj _ (H.property hj.le i).1 (H.property hj.le i).2).val

def layers : H.val.Layers :=
  fun i => (F.packets H hj i).layer (H.property hj.le i).2

def advance : F.Level (j+1) := by
  refine ⟨H.val.expand (F.layers H hj),fun _ i => ?_⟩
  refine ⟨(F.step j hj _ (H.property hj.le i.1).1
    (H.property hj.le i.1).2).property i.2,?_⟩
  rw [B.cap_succ,B.g_succ]
  exact (F.packets H hj i.1).child_rate (H.property hj.le i.1).2 i.2

def path : ∀ j, F.Level j
  | 0 => F.first
  | j+1 => if hj : j < n then F.advance (path j) hj
    else ⟨EntropyHistory.start A,fun h => (hj h).elim⟩

def schedule : EntropySchedule e R U n where
  history j := (F.path j).val
  layer j h := F.layers (F.path j) h
  link j h := by rw [path,dite_eq_left h]; rfl
  L := B.factor
  δ := B.cost
  growth := fun _ _ => le_max_left _ _
  nonneg := fun j _ => B.cost_nonneg j
  factor := fun _ _ _ => le_max_right _ _
  loss := fun _ _ _ => le_rfl

theorem start : F.schedule.history 0 = EntropyHistory.start A := rfl

theorem invariant (hj : j ≤ n) (i : (F.schedule.history j).Index) :
    F.P j ((F.schedule.history j).state i) := ((F.path j).property hj i).1

theorem rate (hj : j ≤ n) (i : (F.schedule.history j).Index) :
    ((F.schedule.history j).state i).Rate (B.cap j) (B.g j) := ((F.path j).property hj i).2

theorem slots_eq (hj : j < n) (i : (F.schedule.history j).Index) :
    (F.schedule.layer j hj i).slots = B.slots j := rfl

def fixed (hj : j < n) : FixedSlots (F.schedule.layer j hj) := by
  have hn : Nonempty (F.schedule.history j).Index := by
    by_contra! h
    have hm := (F.schedule.history j).mass
    simp at hm
  exact ⟨hn.some,fun _ => rfl⟩

theorem layout (a b : ℕ) (ha : a ≤ b) (hb : b ≤ n) :
    ∃ D : EntropyLayout (F.schedule.history a) (F.schedule.history b), D.Resolves :=
  F.schedule.fixed_layout a b ha hb (fun _ _ h => ⟨F.fixed (h.trans_le hb)⟩)

end EntropyRun
end SarnakK.OrdinaryLaw
