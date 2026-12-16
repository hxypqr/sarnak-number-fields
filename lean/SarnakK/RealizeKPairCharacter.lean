module

public import SarnakK.RealizeKPairObstruction

/-!
# The first missing prefix produces a nonzero additive character

The triangular product law gives a direct group proof. Match the two
inputs by elements of the subgroup below the missing coordinate.
The logarithmic product defects agree on the whole initial segment,
whereas the character vanishes on the matching subgroup elements.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev Matrix
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D B : ℕ} {h : NilSize M s D}
    {j : Fin p.dim} {L : Type} [Fintype L]

theorem log_product (h : NilSize M s D) (i : Fin p.dim) {x y a b : M.G}
    (hx : ∀ k, k < i → logarithm h x k = logarithm h a k)
    (hy : ∀ k, k < i → logarithm h y k = logarithm h b k) :
    logarithm h (x*y) i - logarithm h (a*b) i =
      (logarithm h x i - logarithm h a i) + (logarithm h y i - logarithm h b i) := by
  let u (g : M.G) := PowerFlow.ofPoint h g
  have ha := ((u x).before (u a) h i).mp hx
  have hb := ((u y).before (u b) h i).mp hy
  have ht (k : Fin p.dim) (hk : k < i) : M.law.coord (x*y) k = M.law.coord (a*b) k := by
    rw [h.chain.product k (fun l hl => ha l (hl.trans hk)) (fun l hl => hb l (hl.trans hk)),
      ha k hk,hb k hk,sub_self,sub_self,add_zero,add_zero]
  change (u (x*y)).velocity i - (u (a*b)).velocity i =
    ((u x).velocity i - (u a).velocity i) + ((u y).velocity i - (u b).velocity i)
  rw [(u (x*y)).difference _ h i ht,(u x).difference _ h i ha,(u y).difference _ h i hb,
    h.chain.product i ha hb]
  ring

def initialForm (h : NilSize M s D) (z : Set.Iic j → ℤ) (x : M.G) :=
  ∑ i, (z i:ℝ) * logarithm h x i.val

theorem initial_nonzero (h : NilSize M s D) {z : Set.Iic j → ℤ} (hz : ∃ i, z i ≠ 0) :
    ∃ x, initialForm h z x ≠ 0 := by
  obtain ⟨i,hi⟩ := hz
  obtain ⟨x,hx⟩ := (logarithm h).surjective (Pi.single i.val 1)
  refine ⟨x,?_⟩
  unfold initialForm
  rw [hx,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simpa using hi
  intro k _ hki
  rw [Pi.single_eq_of_ne (show k.val ≠ i.val from fun he => hki (Subtype.ext he)),mul_zero]

theorem initial_add (h : NilSize M s D) (z : Set.Iic j → ℤ) {x y a b : M.G}
    (hx : ∀ i, i < j → logarithm h x i = logarithm h a i)
    (hy : ∀ i, i < j → logarithm h y i = logarithm h b i)
    (ha : initialForm h z a = 0) (hb : initialForm h z b = 0)
    (ht : initialForm h z (a*b) = 0) :
    initialForm h z (x*y) = initialForm h z x + initialForm h z y := by
  have he : initialForm h z (x*y) - initialForm h z (a*b) =
      (initialForm h z x - initialForm h z a) + (initialForm h z y - initialForm h z b) := by
    unfold initialForm
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub,← mul_sub,← mul_sub,← mul_add,
      log_product h i.val (fun k hk => hx k (hk.trans_le i.property))
        (fun k hk => hy k (hk.trans_le i.property))]
  rwa [ht,ha,hb,sub_zero,sub_zero,sub_zero] at he

def Obstruction (h : NilSize M s D) (B : ℕ) {G : Type} [Group G] (π : G →* M.G) :=
  ∃ (j : Fin p.dim) (z : Set.Iic j → ℤ), (∀ i, (z i).natAbs ≤ B) ∧
    (∃ x, initialForm h z x ≠ 0) ∧
    (∀ x y, initialForm h z (x*y) = initialForm h z x + initialForm h z y) ∧
    ∀ t, initialForm h z (π t) = 0

theorem projected_obstruction (h : NilSize M s D) {G : Type} [Group G] (π : G →* M.G)
    (A : Matrix (Fin p.dim) L ℤ) (hb : 2 ≤ B) (hn : p.dim ≤ B)
    (ha : ∀ i k, (A i k).natAbs ≤ B)
    (hr : ∀ x, (∃ t, π t = x) ↔ ∃ v, integerRows A *ᵥ v = logarithm h x)
    (hf : ¬ Function.Surjective π) : Obstruction h (B^SmallKernel.exponent p.dim) π := by
  have h' : ¬ Function.Surjective (integerRows A).mulVec :=
    fun ho => hf fun x => (hr x).mpr (ho _)
  obtain ⟨j,hj,z,hz,hi,he⟩ := prefix_obstruction A hb hn ha h'
  have hm (t : G) : initialForm h z (π t) = 0 := by
    obtain ⟨v,hv⟩ := (hr _).mp ⟨t,rfl⟩
    unfold initialForm
    rw [← hv]
    exact he v
  refine ⟨j,z,hz,initial_nonzero h hi,?_,hm⟩
  have match_prefix (x : M.G) : ∃ a, ∀ i, i < j → logarithm h x i = logarithm h (π a) i := by
    obtain ⟨v,hv⟩ := hj (logarithm h x)
    obtain ⟨u,hu⟩ := (logarithm h).surjective (integerRows A *ᵥ v)
    obtain ⟨a,rfl⟩ := (hr u).mpr ⟨v,hu.symm⟩
    exact ⟨a,fun i hi => (hv i hi).symm.trans (congrFun hu.symm i)⟩
  intro x y
  obtain ⟨a,ha⟩ := match_prefix x
  obtain ⟨b,hb⟩ := match_prefix y
  exact initial_add h z ha hb (hm a) (hm b) (by rw [← map_mul,hm])

end SarnakK.PrimeTransfer.MarkWave.NilPair
