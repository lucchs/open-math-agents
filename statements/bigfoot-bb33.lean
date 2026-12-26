import Mathlib

/-!
# Bigfoot: does this 3-state 3-symbol machine ever halt?

Source: https://wiki.bbchallenge.org/wiki/Bigfoot
Credit: @lucchs

The page states the high-level process of the 3-state 3-symbol Turing machine
"Bigfoot":

Start from `(a, b, c) = (2, 1, 2)`. Repeat: write `b = 6q + r` with `0 ≤ r < 6`
and replace `(a, b, c)` according to the six cases below. In case `r = 2`,
stop if `a = 0`.

The question is whether this process ever stops, equivalently whether the
machine "Bigfoot" halts on a blank tape. The page reports this as undecided
and expected never to stop. The theorem says that the process never stops;
its negation (that it stops after some number of steps) is an equally good
answer.

Note: an earlier merged version of this file stated only structural
invariants of the process (a "partial formalization") and did not state the
halting question itself. This version restores the faithful statement: the
theorem below is exactly the undecided non-halting claim.
-/

namespace OMA.S_bigfoot_bb33

/-- The Bigfoot high-level step. It returns `none` when the process stops:
this happens in case `b % 6 = 2` when `a = 0`. -/
def bigfoot : Nat × Nat × Nat → Option (Nat × Nat × Nat)
  | (a, b, c) =>
    let q := b / 6
    match b % 6 with
    | 0 => some (a, 8 * q + c - 1, 2)
    | 1 => some (a + 1, 8 * q + c - 1, 3)
    | 2 => if a = 0 then none else some (a - 1, 8 * q + c + 3, 2)
    | 3 => some (a, 8 * q + c + 1, 5)
    | 4 => some (a + 1, 8 * q + c + 3, 2)
    | _ => some (a, 8 * q + c + 5, 3)

/-- A partial map `f` stops from `s` after a finite number of steps when the
iterated map reaches `none`. -/
def Halts {S : Type} (f : S → Option S) (s : S) : Prop :=
  ∃ n : Nat, Nat.rec (motive := fun _ => Option S) (some s)
    (fun _ o => o.bind f) n = none

/-- Starting from `(a, b, c) = (2, 1, 2)`, the Bigfoot process never stops
(equivalently, the machine "Bigfoot" never halts on a blank tape). -/
theorem main : ¬ Halts bigfoot (2, 1, 2) := by
  sorry

end OMA.S_bigfoot_bb33
