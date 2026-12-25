import Mathlib

/-!
# Maximum number of non-attacking rook placements on 15 × 15 permutation grids

Source: https://arxiv.org/abs/2609.03081
Credit: @lucchs

For a permutation `w : Equiv.Perm (Fin n)`, the permutation grid `Grid(w)` is the
`n × n` array whose cell `(i, w i)` is black and whose other cells are white.

Two white cells lie in the same across word when they are in the same row and every
cell between them in that row is white. They lie in the same down word when they are
in the same column and every cell between them in that column is white.

A complete non-attacking rook placement on `Grid(w)` is a set of white cells that
contains exactly one cell in every across word and exactly one cell in every down word.
`rookCount w` is the number `r(w)` of such placements, and `maxRookCount n` is
`M(n) = max_{w ∈ S_n} r(w)`.

The source asks: determine `M(15)` and exhibit a permutation `w ∈ S_15` attaining it.
The value `M(15)` is not known at the time of writing, so the theorem below states the
part of the question that can be written without that value: a permutation of `Fin 15`
attains the maximum `M(15)`.
-/

namespace OMA.S_max_rook_placements_permutation_grids

open Classical

/-- A cell `(i, j)` is white in the permutation grid of `w` when `j ≠ w i`. -/
def IsWhite {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n × Fin n) : Prop :=
  c.2 ≠ w c.1

/-- Two cells lie in the same across word of the permutation grid of `w` when they are
white, in the same row, and every cell between them in that row is white. -/
def SameAcross {n : ℕ} (w : Equiv.Perm (Fin n)) (c d : Fin n × Fin n) : Prop :=
  c.1 = d.1 ∧ IsWhite w c ∧ IsWhite w d ∧
    ∀ j : Fin n, (c.2 ≤ j ∧ j ≤ d.2) ∨ (d.2 ≤ j ∧ j ≤ c.2) → IsWhite w (c.1, j)

/-- Two cells lie in the same down word of the permutation grid of `w` when they are
white, in the same column, and every cell between them in that column is white. -/
def SameDown {n : ℕ} (w : Equiv.Perm (Fin n)) (c d : Fin n × Fin n) : Prop :=
  c.2 = d.2 ∧ IsWhite w c ∧ IsWhite w d ∧
    ∀ i : Fin n, (c.1 ≤ i ∧ i ≤ d.1) ∨ (d.1 ≤ i ∧ i ≤ c.1) → IsWhite w (i, c.2)

/-- A complete non-attacking rook placement on `Grid(w)`: a set of white cells that meets
every across word and every down word in exactly one cell. -/
def IsRookPlacement {n : ℕ} (w : Equiv.Perm (Fin n)) (R : Finset (Fin n × Fin n)) : Prop :=
  (∀ c ∈ R, IsWhite w c) ∧
    (∀ c : Fin n × Fin n, IsWhite w c →
      ∃! r : Fin n × Fin n, r ∈ R ∧ SameAcross w r c) ∧
    (∀ c : Fin n × Fin n, IsWhite w c →
      ∃! r : Fin n × Fin n, r ∈ R ∧ SameDown w r c)

/-- The number `r(w)` of complete non-attacking rook placements on `Grid(w)`. -/
noncomputable def rookCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (IsRookPlacement w)).card

/-- `M(n) = max_{w ∈ S_n} r(w)`. -/
noncomputable def maxRookCount (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).sup rookCount

theorem main :
    ∃ w : Equiv.Perm (Fin 15),
      rookCount w = maxRookCount 15 ∧
        ∀ v : Equiv.Perm (Fin 15), rookCount v ≤ rookCount w := by
  sorry

end OMA.S_max_rook_placements_permutation_grids
