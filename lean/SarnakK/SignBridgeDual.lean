module

public import SarnakK.SignBridgeLaw

/-!
# One distinguished vertex and the remaining factors

In each direction the factors meeting the opposite face can depend
on all the later steps. This recursive condition survives translation,
conjugation and products. It also allows factors on two disjoint faces
to be put into the same mixed cube.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {G : Type} [AddCommGroup G]

def UnitTest (f : G → ℂ) : Prop := ∀ x, ‖f x‖ ≤ 1

def Dual : ℕ → (List G → G → ℂ) → Prop
  | 0, F => ∀ x, F [] x = 1
  | n+1, F => ∃ B : List G → G → ℂ, (∀ t, UnitTest (B t)) ∧
      ∀ h, ∃ A : List G → G → ℂ, Dual n A ∧
        ∀ t x, F (h::t) x = A t x * B t (x+h)

def vdiff (f : G → ℂ) (h x : G) : ℂ := f x * conj (f (x+h))

theorem UnitTest.vdiff {f : G → ℂ} (hf : UnitTest f) (h : G) :
    UnitTest (vdiff f h) := by
  intro x
  rw [DifferenceLaw.vdiff,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

def corner : List G → (G → ℂ) → G → ℂ
  | [], _ => fun _ => 1
  | h::t, f => fun x => corner t (vdiff f h) x * conj (f (x+h))

def vertices (t : List G) (f : G → ℂ) (x : G) := f x * corner t f x

theorem vertices_nil (f : G → ℂ) (x : G) : vertices [] f x = f x := by simp [vertices,corner]

theorem vertices_cons (h : G) (t : List G) (f : G → ℂ) (x : G) :
    vertices (h::t) f x = vertices t (vdiff f h) x := by
  rw [vertices,corner,vertices]
  unfold vdiff
  ring

theorem Dual.factors {f : G → ℂ} (hf : UnitTest f) (n : ℕ) :
    Dual n (fun t x => corner t f x) := by
  induction n generalizing f with
  | zero => exact fun _ => rfl
  | succ n ih =>
    refine ⟨fun _ x => conj (f x),?_,fun h => ⟨_,ih (hf.vdiff h),fun _ _ => rfl⟩⟩
    exact fun _ x => by simpa using hf x

variable {m n : ℕ} {F B : List G → G → ℂ}

theorem Dual.mix (hf : Dual n F) (hb : Dual n B) (y : G) :
    Dual n (fun t x => F t x * conj (B t (x+y))) := by
  induction n generalizing F B with
  | zero =>
    intro x
    simp [hf x,hb (x+y)]
  | succ n ih =>
    obtain ⟨U,hu,ha⟩ := hf
    obtain ⟨V,hv,hb'⟩ := hb
    refine ⟨fun t x => U t x * conj (V t (x+y)),?_,?_⟩
    · intro t x
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu _ _)).trans (hv _ _)
    intro h
    obtain ⟨A,hA,he⟩ := ha h
    obtain ⟨C,hC,he'⟩ := hb' h
    refine ⟨_,ih hA hC,?_⟩
    intro t x
    dsimp only
    rw [he,he',map_mul,add_right_comm x y h]
    ring

theorem Dual.join (hf : Dual n F) (hb : Dual m B) :
    Dual (n+m) (fun t x => F (t.take n) x * B (t.drop n) x) := by
  induction n generalizing F with
  | zero =>
    have hz : ∀ x, F [] x = 1 := hf
    simpa only [Nat.zero_add,List.take_zero,List.drop_zero,hz,one_mul] using hb
  | succ n ih =>
    obtain ⟨U,hu,ha⟩ := hf
    rw [Nat.succ_add]
    refine ⟨fun t => U (t.take n),fun _ => hu _,?_⟩
    intro h
    obtain ⟨A,hA,he⟩ := ha h
    refine ⟨_,ih hA,?_⟩
    intro t x
    simp only [List.take_succ_cons,List.drop_succ_cons,he]
    ring

end SarnakK.DifferenceLaw
