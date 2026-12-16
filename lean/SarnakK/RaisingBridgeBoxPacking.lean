module

public import SarnakK.RaisingBridgeLocalWindows
public import SarnakK.TimedBoxMass

/-!
# Packing cut windows with separated centres

Each centre carries a disjoint positive cube. For a fixed site, all
cubes carried by windows meeting the site lie in one centred box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MarkWave OrdinaryLaw Frequency
local notation "J" => Fin (Module.finrank ℚ K)

variable {e : Coordinates K} {ι : Type} {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)}
    {L X H B c : ℝ} {k : ℕ}

theorem short_cube_bound (e : Coordinates K) {r : ℝ} {v w : 𝓞 K}
    (hv : v ∈ cube e (⌊r⌋₊+1)) (hw : w ∈ cube e (⌊r⌋₊+1)) (hr : 0 ≤ r) (j : J) :
    |(e (v-w) j : ℝ)| ≤ r := by
  obtain ⟨hv₁,hv₂⟩ := (mem_cube_coords e _ _).mp hv j
  obtain ⟨hw₁,hw₂⟩ := (mem_cube_coords e _ _).mp hw j
  rw [map_sub,Pi.sub_apply]
  exact le_trans (by exact_mod_cast (show |e v j - e w j| ≤ (⌊r⌋₊:ℤ) by
    rw [abs_le]; omega) : |((e v j - e w j:ℤ):ℝ)| ≤ (⌊r⌋₊:ℝ)) (Nat.floor_le hr)

theorem short_cube_le (e : Coordinates K) {r : ℝ} {v : 𝓞 K}
    (hv : v ∈ cube e (⌊r⌋₊+1)) (hr : 0 ≤ r) (j : J) :
    |(e v j : ℝ)| ≤ r := by
  have h : (0 : 𝓞 K) ∈ cube e (⌊r⌋₊+1) := by
    rw [mem_cube_coords]
    simp
  simpa using short_cube_bound e hv h hr j

theorem CutWindows.pack (w : CutWindows e x I L X H B c k)
    (hc : 0 < c) (hH : 0 < H) (u : Finset ι) (T : Finset (𝓞 K))
    (ht : ∀ i ∈ u, ∀ v ∈ cube e (⌊c/2*H⌋₊+1), x i + v ∈ T) :
    ((u.card:ℝ)*H^dK)*(c/2)^dK ≤ (T.card:ℝ) := by
  let U := cube e (⌊c/2*H⌋₊+1)
  let f : ↥u × ↥U → ↥T := fun a => ⟨x a.1.val + a.2.val,ht _ a.1.property _ a.2.property⟩
  have hinj : Function.Injective f := by
    rintro ⟨i,v⟩ ⟨j,a⟩ he
    have he' : x i.val + v.val = x j.val + a.val := congrArg Subtype.val he
    have hij : i = j := by
      apply Subtype.ext
      by_contra hne
      obtain ⟨l,hl⟩ := w.apart _ _ hne
      rw [show x i.val - x j.val = a.val - v.val by linear_combination he'] at hl
      have h' := hl.trans (short_cube_bound e a.property v.property (by positivity) l)
      linarith only [h',mul_pos hc hH]
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he'))
  have hi := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hi
  unfold U at hi
  rw [card_cube] at hi
  refine le_trans ?_ (Nat.cast_le.mpr hi)
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,← mul_pow,mul_comm H]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by simpa using (Nat.lt_floor_add_one (c/2*H)).le) _) (by positivity)

theorem CutWindows.overlap [Fintype ι] (w : CutWindows e x I L X H B c k)
    (hc : 0 < c) (hB : 0 ≤ B) (hH : 1 ≤ H) (n : 𝓞 K) :
    ((Finset.univ.filter fun i => n ∈ I i).card:ℝ) ≤
      (2*(B+c)+1)^dK / (c/2)^dK := by
  have h := zero_lt_one.trans_le hH
  let u := Finset.univ.filter fun i => n ∈ I i
  let R := (B+c)*H
  have hr : 0 ≤ R := by unfold R; positivity
  let T := (centredBox e R).image (n+·)
  have ht (i) (hi : i ∈ u) (v) (hv : v ∈ cube e (⌊c/2*H⌋₊+1)) : x i + v ∈ T := by
    refine Finset.mem_image.mpr ⟨x i+v-n,?_,by abel⟩
    rw [box_le_iff e hr]
    intro j
    have hb := (box_le_iff e (by positivity) _).mp
      (w.sites i n (Finset.mem_filter.mp hi).2) j
    rw [show x i+v-n = v-(n-x i) by abel,map_sub,Pi.sub_apply,Int.cast_sub]
    exact (abs_sub _ _).trans ((add_le_add (short_cube_le e hv (by positivity) j) hb).trans
      (by unfold R; linarith only [mul_pos hc h]))
  have hcard : (T.card:ℝ) ≤ (2*(B+c)+1)^dK * H^dK := by
    refine (Nat.cast_le.mpr (Finset.card_image_le (f := (n+·)) (s := centredBox e R))).trans ?_
    rw [centredBox_card,Nat.cast_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    have hm := Nat.floor_le hr
    unfold R at hm
    linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < H^dK by positivity)
  rw [mul_right_comm]
  exact (w.pack hc h u T ht).trans hcard

end SarnakK.PrimeTransfer
