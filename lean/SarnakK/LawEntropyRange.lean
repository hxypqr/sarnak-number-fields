module

public import SarnakK.LawEntropyReservoir

/-!
# The dyadic range of a slot

Each cell is one retained colour in one dyadic prime list. Its
nominal norm is the minimum actual norm in the fibre, so the nominal
generator can also be chosen as an actual prime generator.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Finset Hecke Seed Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L}

structure Range (P : Source A) (_G : Mesh K C L) where
  v : ℝ
  pos : 0 < v
  start : ℕ
  large : P.N ≤ start
  five : 5 ≤ start
  enough : 8 * bins K C L ≤ P.c * start
  sparse : 2 * (P.c+2) * v ≤ start
  fine : 2 ≤ L

namespace Range
variable (B : Range P G)

def doublings := ⌈4 * B.v / P.c⌉₊
def stop := 2 ^ B.doublings * B.start
def bands : Finset ℕ := Ico B.start B.stop

abbrev Cell := Σ i : ↥B.bands, ↥(P.keep G i)
abbrev Labels (j : B.Cell) := ↥(P.fibre G j.1 j.2)
abbrev generator (j : B.Cell) (p : B.Labels j) : 𝓞 K := p.val
abbrev ideal (j : B.Cell) (p : B.Labels j) := Ideal.span {B.generator j p}

theorem lower (j : B.Cell) : B.start ≤ j.1.val := (mem_Ico.mp j.1.property).1
theorem upper (j : B.Cell) : j.1.val < B.stop := (mem_Ico.mp j.1.property).2

theorem two (j : B.Cell) : Nontrivial (B.Labels j) := by
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_
  rw [Fintype.card_coe]
  exact P.two G j.1 (B.large.trans (B.lower j)) (B.five.trans (B.lower j))
    (B.enough.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (B.lower j)) P.pos.le))
    j.2 j.2.property

theorem member (j : B.Cell) (p : B.Labels j) :
    B.generator j p ∈ A.T (2^j.1.val) :=
  P.subset _ (B.large.trans (B.lower j)) (mem_filter.mp p.property).1

theorem colour (j : B.Cell) (p : B.Labels j) :
    G.colour j.1 (B.generator j p) = j.2.val := (mem_filter.mp p.property).2

theorem prime (j : B.Cell) (p : B.Labels j) : Prime (B.ideal j p) :=
  (A.bounds _ _ (B.member j p)).1

theorem limits (j : B.Cell) (p : B.Labels j) :
    (3:ℝ)/4 * scale K j.1 ≤ norm (B.generator j p) ∧
      norm (B.generator j p) ≤ (5:ℝ)/4 * scale K j.1 :=
  band_norm A (B.member j p)

theorem arch (j : B.Cell) (p q : B.Labels j) :
    dist (point j.1 (B.generator j p)).1 (point j.1 (B.generator j q)).1 ≤ 1 / (L : ℝ) :=
  G.arch_close A (B.member j p) (B.member j q) ((B.colour j p).trans (B.colour j q).symm)

theorem least (j : B.Cell) : ∃ p : B.Labels j, ∀ q : B.Labels j,
    norm (B.generator j p) ≤ norm (B.generator j q) := by
  let _ := B.two j
  obtain ⟨p,_,h⟩ := exists_min_image univ (fun p : B.Labels j => norm (B.generator j p))
    univ_nonempty
  exact ⟨p,fun q => h q (mem_univ q)⟩

def nominal (j : B.Cell) : 𝓞 K := B.generator j (B.least j).choose

def x (j : B.Cell) := norm (B.nominal j)

theorem x_pos (j : B.Cell) : 0 < B.x j :=
  (mul_pos (by norm_num) (scale_pos K j.1)).trans_le (B.limits j (B.least j).choose).1

theorem x_lower (j : B.Cell) (p : B.Labels j) :
    B.x j ≤ norm (B.generator j p) := (B.least j).choose_spec p

theorem x_close (j : B.Cell) (p : B.Labels j) :
    norm (B.generator j p) ≤ (1 + 2 / (L : ℝ)) * B.x j :=
  G.norm_close A (B.member j p) (B.member j (B.least j).choose)
    ((B.colour j p).trans (B.colour j _).symm)

theorem x_upper (j : B.Cell) (p : B.Labels j) :
    norm (B.generator j p) ≤ 2 * B.x j := by
  have hL : 2 ≤ (L:ℝ) := by exact_mod_cast B.fine
  have h : 2 / (L:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hL
  exact (B.x_close j p).trans (mul_le_mul_of_nonneg_right (by linarith) (B.x_pos j).le)

end Range
end SarnakK.OrdinaryLaw.EntropyGrid
