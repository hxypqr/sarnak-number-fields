module

public import SarnakK.RowBridgeMixed
public import SarnakK.ResidueObservation

/-!
# Fixed least-square selectors and hypothetical prime rows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V D I : Type} [Fintype V] [Fintype D]

def lowestScore {L : Type} [Fintype L] [Nonempty L] (score : L → ℝ) : L :=
  Classical.choose (Finset.exists_min_image Finset.univ score Finset.univ_nonempty)

theorem lowestScore_le {L : Type} [Fintype L] [Nonempty L] (score : L → ℝ) (i : L) :
    score (lowestScore score) ≤ score i :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ score Finset.univ_nonempty)).2
    i (Finset.mem_univ _)

def chooseComposite {L : Type} [Fintype L] [Nonempty L] (u A : V → ℝ)
    (B : L → V → ℝ) : V → ℝ :=
  B (lowestScore (fun j => loss u (B j) A))

theorem chooseComposite_le {L : Type} [Fintype L] [Nonempty L] (u A : V → ℝ)
    (B : L → V → ℝ) (i : L) :
    loss u (chooseComposite u A B) A ≤ loss u (B i) A :=
  lowestScore_le (fun j => loss u (B j) A) i

def choosePrime {L : Type} [Fintype L] [Nonempty L] (w : V → ℝ)
    (g : V → D → ℝ) (f : D → V → ℝ) (B : L → V → ℝ) : V → ℝ :=
  B (lowestScore (fun j =>
    loss (jointWeight w g) (expand D (B j)) (fun x => f x.2 x.1)))

theorem choosePrime_le {L : Type} [Fintype L] [Nonempty L] (w : V → ℝ)
    (g : V → D → ℝ) (f : D → V → ℝ) (B : L → V → ℝ) (i : L) :
    loss (jointWeight w g) (expand D (choosePrime w g f B)) (fun x => f x.2 x.1) ≤
    loss (jointWeight w g) (expand D (B i)) (fun x => f x.2 x.1) :=
  lowestScore_le (fun j =>
    loss (jointWeight w g) (expand D (B j)) (fun x => f x.2 x.1)) i

variable {Z L : I → Type} [∀ i, Fintype (Z i)] [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (r : ∀ i, V → Z i) (W : V → ℝ) (g : V → D → ℝ) (f : D → V → ℝ)
    (B : ∀ i, Z i → L i → V → ℝ)

def bestRow (i : I) (a : Z i) : V → ℝ :=
  choosePrime (fun x => W x * residueHit r i a x) g f (B i a)

def hypothetical (x : V) (i : I) : ℝ := bestRow r W g f B i (r i x) x

theorem hypothetical_bound (hb : ∀ i a j x, |B i a j x| ≤ 1) (x : V) (i : I) :
    |hypothetical r W g f B x i| ≤ 1 := hb i (r i x) _ x

theorem hypothetical_hit (z : ∀ i, Z i) (x : V) (i : I)
    (hx : markVector (residueHit r) z x i ≠ 0) :
    hypothetical r W g f B x i = bestRow r W g f B i (z i) x := by
  have he : z i = r i x := by
    by_contra hn
    exact hx (ite_eq_right hn)
  rw [hypothetical,he]

theorem bestRow_le (z : ∀ i, Z i) (i : I) (j : L i) :
    loss (jointWeight (onRow W (markVector (residueHit r) z) i) g)
      (expand D (bestRow r W g f B i (z i))) (fun x => f x.2 x.1) ≤
    loss (jointWeight (onRow W (markVector (residueHit r) z) i) g)
      (expand D (B i (z i) j)) (fun x => f x.2 x.1) :=
  choosePrime_le (fun x => W x * residueHit r i (z i) x) g f (B i (z i)) j

end SarnakK.RecordFit
