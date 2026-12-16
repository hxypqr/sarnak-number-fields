module

public import SarnakK.PlaneKBracketSize
public import SarnakK.RealizeKGraphLift

/-!
# Extending a vector-valued Freiman map to the fourfold difference set
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}
variable [DecidableEq G] [DecidableEq F] (f : G → F) {A B : Finset G}

def extend (B : Finset G) (x : G) : F :=
  if h : ∃ v, (x,v) ∈ quad (graph f B) then h.choose else 0

theorem extend_mem {x : G} (hx : x ∈ quad B) : (x,extend f B x) ∈ quad (graph f B) := by
  have h : ∃ v, (x,v) ∈ quad (graph f B) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_add.mp hv
    have hg (t : G) (ht : t ∈ B) : (t,f t) ∈ graph f B :=
      Finset.mem_image.mpr ⟨t,ht,rfl⟩
    exact ⟨f a+f b-(f c+f d),Finset.sub_mem_sub (Finset.add_mem_add (hg a ha) (hg b hb))
      (Finset.add_mem_add (hg c hc) (hg d hd))⟩
  rw [extend,dite_eq_left h]
  exact h.choose_spec

variable {f}

set_option maxHeartbeats 500000 in
theorem Freiman.sum (hf : Freiman f 6 B) {u v w : G × F}
    (hu : u ∈ quad (graph f B)) (hv : v ∈ quad (graph f B))
    (hw : w ∈ quad (graph f B)) (he : u.1+v.1 = w.1) : u+v = w := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hu
  obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_sub.mp hv
  obtain ⟨e,he',g,hg,rfl⟩ := Finset.mem_sub.mp hw
  change a.1-b.1+(c.1-d.1) = e.1-g.1 at he
  have hp : a.1+c.1+g.1 = b.1+d.1+e.1 := by
    calc
      _ = b.1+d.1+g.1+(a.1-b.1+(c.1-d.1)) := by abel
      _ = _ := by rw [he]; abel
  have hi := hf (three_pairs ha hc hg) (three_pairs hb hd he') hp
  calc
    _ = (a+c+g)-(b+d)-g := by abel
    _ = _ := by rw [hi]; abel

theorem Freiman.add (hf : Freiman f 6 B) {x y : G}
    (hx : x ∈ quad B) (hy : y ∈ quad B) (hxy : x+y ∈ quad B) :
    extend f B (x+y) = extend f B x + extend f B y :=
  congrArg Prod.snd (hf.sum (extend_mem f hx) (extend_mem f hy) (extend_mem f hxy) rfl).symm

theorem Freiman.sub (hf : Freiman f 6 B) {x y : G} (hx : x ∈ B) (hy : y ∈ B) :
    extend f B (x-y) = f x - f y := by
  have hg (t : G) (ht : t ∈ B) : (t,f t) ∈ graph f B :=
    Finset.mem_image.mpr ⟨t,ht,rfl⟩
  have hz : (0 : G × F) ∈ quad (graph f B) := by
    simpa using sub_mem_quad (hg x hx) (hg x hx)
  have he := hf.sum (extend_mem f (sub_mem_quad hx hy)) hz
    (sub_mem_quad (hg x hx) (hg y hy)) (add_zero _)
  rw [add_zero] at he
  exact congrArg Prod.snd he

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
