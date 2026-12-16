module

public import SarnakK.RealizeKGraphFreiman

/-!
# A local frequency homomorphism on the fourfold difference set

Projection injectivity for six-term sums supplies the additive identity
for three elements of 2B−2B. On B−B the extension is the original
frequency difference, so translating a dense patch only changes the
frequencies by a constant.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] {ψ : G → AddChar G ℂ} {B : Finset G}

def quad {I : Type} [AddCommGroup I] [DecidableEq I] (X : Finset I) : Finset I := X + X - (X + X)

theorem three_pairs {I : Type} [AddCommGroup I] [DecidableEq I] {X : Finset I} {a b c : I}
    (ha : a ∈ X+X) (hb : b ∈ X+X) (hc : c ∈ X+X) :
    a+b+c ∈ (6:ℕ) • X := by
  rw [show (6:ℕ) = 2+2+2 from rfl,add_nsmul,add_nsmul,two_nsmul]
  exact Finset.add_mem_add (Finset.add_mem_add ha hb) hc

set_option maxHeartbeats 500000 in
theorem FreimanOn.quad_add (hf : FreimanOn ψ 6 B) {u v w : G × AddChar G ℂ}
    (hu : u ∈ quad (frequencyGraph ψ B)) (hv : v ∈ quad (frequencyGraph ψ B))
    (hw : w ∈ quad (frequencyGraph ψ B)) (he : u.1 + v.1 = w.1) :
    u+v = w := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hu
  obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_sub.mp hv
  obtain ⟨e,he',f,hf',rfl⟩ := Finset.mem_sub.mp hw
  change a.1-b.1 + (c.1-d.1) = e.1-f.1 at he
  have hp : a.1+c.1+f.1 = b.1+d.1+e.1 := by
    calc
      _ = b.1+d.1+f.1 + (a.1-b.1+(c.1-d.1)) := by abel
      _ = _ := by rw [he]; abel
  have h := hf (three_pairs ha hc hf') (three_pairs hb hd he') hp
  calc
    _ = (a+c+f) - (b+d) - f := by abel
    _ = _ := by rw [h]; abel

def localFrequency (ψ : G → AddChar G ℂ) (B : Finset G) (x : G) : AddChar G ℂ :=
  if h : ∃ χ, (x,χ) ∈ quad (frequencyGraph ψ B) then h.choose else 0

theorem localFrequency_mem {x : G} (hx : x ∈ quad B) :
    (x,localFrequency ψ B x) ∈ quad (frequencyGraph ψ B) := by
  have he : ∃ χ, (x,χ) ∈ quad (frequencyGraph ψ B) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_add.mp hv
    have hg (t : G) (ht : t ∈ B) : (t,ψ t) ∈ frequencyGraph ψ B :=
      Finset.mem_image.mpr ⟨t,ht,rfl⟩
    exact ⟨ψ a + ψ b - (ψ c + ψ d), Finset.sub_mem_sub
      (Finset.add_mem_add (hg _ ha) (hg _ hb)) (Finset.add_mem_add (hg _ hc) (hg _ hd))⟩
  rw [localFrequency,dite_eq_left he]
  exact he.choose_spec

theorem FreimanOn.local_add (hf : FreimanOn ψ 6 B) {x y : G}
    (hx : x ∈ quad B) (hy : y ∈ quad B) (hxy : x+y ∈ quad B) :
    localFrequency ψ B (x+y) = localFrequency ψ B x + localFrequency ψ B y :=
  congrArg Prod.snd (hf.quad_add (localFrequency_mem hx) (localFrequency_mem hy)
    (localFrequency_mem hxy) rfl).symm

theorem sub_mem_quad {I : Type} [AddCommGroup I] [DecidableEq I] {X : Finset I} {x y : I}
    (hx : x ∈ X) (hy : y ∈ X) : x-y ∈ quad X := by
  rw [show x-y = x+x-(y+x) by abel]
  exact Finset.sub_mem_sub (Finset.add_mem_add hx hx) (Finset.add_mem_add hy hx)

theorem FreimanOn.local_sub (hf : FreimanOn ψ 6 B) {x y : G} (hx : x ∈ B) (hy : y ∈ B) :
    localFrequency ψ B (x-y) = ψ x - ψ y := by
  have hg (t : G) (ht : t ∈ B) : (t,ψ t) ∈ frequencyGraph ψ B :=
    Finset.mem_image.mpr ⟨t,ht,rfl⟩
  have hz : (0 : G × AddChar G ℂ) ∈ quad (frequencyGraph ψ B) := by
    simpa using sub_mem_quad (hg _ hx) (hg _ hx)
  have he := hf.quad_add (localFrequency_mem (sub_mem_quad hx hy)) hz
    (sub_mem_quad (hg _ hx) (hg _ hy)) (add_zero _)
  rw [add_zero] at he
  exact congrArg Prod.snd he

end SarnakK.Hecke.CoordinateInverse.Derivative
