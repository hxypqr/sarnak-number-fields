module

public import SarnakK.RaisingBridgeFreeze
public import SarnakK.RaisingBridgeSubwindow

/-!
# Selecting one approximating piece per window

Errors are summed on the disjoint fibres before paying for the number of
pieces. This order keeps the loss independent of the refinement scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open ColourMatrix

theorem best_piece {α Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (S : Finset α) (key : α → Ω) (f : α → ℂ) (g : Ω → α → ℂ)
    (err : α → ℝ) (h : ∀ n ∈ S, ‖f n - g (key n) n‖ ≤ err n) :
    ∃ a : Ω, ‖∑ n ∈ S, f n‖ ≤
      Fintype.card Ω * ‖∑ n ∈ S with key n = a, g a n‖ + ∑ n ∈ S, err n := by
  let G (a : Ω) := ∑ n ∈ S with key n = a, g a n
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun a => ‖G a‖) Finset.univ_nonempty
  let F (n : α) := g (key n) n
  have he : ∑ n ∈ S, F n = ∑ a, G a := by
    rw [← S.sum_fiberwise key F]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n hn =>
      congrArg (fun i => g i n) (Finset.mem_filter.mp hn).2
  have hG : ‖∑ n ∈ S, F n‖ ≤ Fintype.card Ω * ‖G a‖ := by
    rw [he]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ha).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hf : ‖∑ n ∈ S, f n - ∑ n ∈ S, F n‖ ≤ ∑ n ∈ S, err n := by
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)
  rw [norm_sub_rev] at hf
  exact ⟨a,(norm_le_norm_add_norm_sub _ _).trans (add_le_add hG hf)⟩

def PiecePeriod (D : ℕ) (ψ : 𝓞 K → ℂ) : Prop :=
  (∀ n, ‖ψ n‖ ≤ 1) ∧ ∃ d : ℕ, 0 < d ∧ d ≤ D ∧
    ∀ x y, reduceLabel K d x = reduceLabel K d y → ψ x = ψ y

omit [NumberField K] in
theorem label_dvd {m n : ℕ} (h : m ∣ n) {x y : 𝓞 K}
    (he : reduceLabel K n x = reduceLabel K n y) :
    reduceLabel K m x = reduceLabel K m y := by
  have h' : (m:𝓞 K) ∣ (n:𝓞 K) := Nat.cast_dvd_cast h
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    (h'.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he))))

omit [NumberField K] in
theorem PiecePeriod.fibre {D d : ℕ} {ψ : 𝓞 K → ℂ} (hp : PiecePeriod D ψ)
    (hd : 0 < d) (hd' : d ≤ D) {key : 𝓞 K → Fin d}
    (hk : ∀ x y, reduceLabel K d x = reduceLabel K d y → key x = key y)
    (a : Fin d) :
    PiecePeriod (D*D) (fun n => if key n = a then ψ n else 0) := by
  obtain ⟨hu,t,ht,ht',he⟩ := hp
  refine ⟨?_,t*d,by positivity,Nat.mul_le_mul ht' hd',?_⟩
  · intro n
    dsimp only
    split
    · exact hu _
    simp
  intro x y hxy
  dsimp only
  rw [he x y (label_dvd (dvd_mul_right t d) hxy),hk x y (label_dvd (dvd_mul_left d t) hxy)]

omit [NumberField K] in
theorem fibre_sum {Ω : Type} [DecidableEq Ω] {d : ℕ}
    (S : Finset (𝓞 K)) (I : Set (𝓞 K)) (box : 𝓞 K → Ω) (key : 𝓞 K → Fin d)
    (f ψ g : 𝓞 K → ℂ) (a : Ω × Fin d) :
    (∑ n ∈ S.filter (fun n => n ∈ I) with (box n,key n) = a, f n * ψ n * g n) =
    ∑ n ∈ S with n ∈ I ∧ box n = a.1, f n * (if key n = a.2 then ψ n else 0) * g n := by
  rcases a with ⟨b,c⟩
  rw [Finset.filter_filter,Finset.sum_filter,Finset.sum_filter]
  exact Finset.sum_congr rfl fun n _ => by
    by_cases hi : n ∈ I <;> by_cases hb : box n = b <;> by_cases hc : key n = c <;>
      simp [hi,hb,hc]

end SarnakK.PrimeTransfer
