import Mathlib

/-!
# Is there a shorter single equation for Boolean algebra in `or` and `not`?

Source: https://fitelson.org/new_shortest_single_axioms.pdf
Credit: @lucchs

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Source conventions (Fitelson and Walsh, *New Short(est) Single Axioms for Classical Logic*):
- An equation `t = x` has `x` a variable and `t` built from variables, `or` and `not`.
- Its weight (called length on the problem page) counts all symbol occurrences in `t`, the
  variable `x`, and one occurrence of `=`; so the length is `t.size + 2`.
- An identity is a single axiom when it is valid in the two-element Boolean algebra and its
  equational consequences include a complete basis (Meredith's `O,N` basis below).
- The paper proves no single axiom has weight below 17 and gives one of weight 20; the
  question asks whether one of weight at most 19 exists.
-/

namespace OMA.S_boolean_identity_or_not_19

/-- Terms built from variables, a unary operation (`not`) and a binary operation (`or`). -/
inductive T : Type
  | var (n : Nat) : T
  | neg (a : T) : T
  | disj (a b : T) : T

/-- Number of symbol occurrences in a term: every variable, `not` and `or` counts once. -/
def T.size : T → Nat
  | var _ => 1
  | neg a => a.size + 1
  | disj a b => a.size + b.size + 1

/-- Evaluate a term in an algebra with unary `neg` and binary `or` under assignment `e`. -/
def T.ev {A : Type} (neg : A → A) (or : A → A → A) (e : Nat → A) : T → A
  | var i => e i
  | T.neg a => neg (a.ev neg or e)
  | T.disj a b => or (a.ev neg or e) (b.ev neg or e)

/-- There is an identity `t = x` (with `x` a variable) of length `t.size + 2 ≤ 19`
that is valid in Boolean algebra and whose equational consequences include a complete
basis for Boolean algebra: Meredith's `O,N` basis
`O N O N p q p = p` and `O N O N p q O r q = O q O r p`. -/
theorem main :
    ∃ (t : T) (x : Nat), t.size + 2 ≤ 19 ∧
      (∀ e : Nat → Bool, t.ev Bool.not Bool.or e = e x) ∧
      ∀ (A : Type) (n : A → A) (o : A → A → A),
        (∀ e : Nat → A, t.ev n o e = e x) →
          (∀ p q : A, o (n (o (n p) q)) p = p) ∧
          (∀ p q r : A, o (n (o (n p) q)) (o r q) = o q (o r p)) := by
  sorry

end OMA.S_boolean_identity_or_not_19
