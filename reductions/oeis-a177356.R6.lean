import OMAStatements.S_oeis_a177356
import Mathlib.Tactic

-- Reduction oeis-a177356.R6 of A177356: a(n) is the index of the first 0 term in the rumor sequence with initial 0th term 1 and parameters b = 2 and n.
-- Credit: @lucchs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This is reduction R2 (by @Gallium71) with two residual cases
-- discharged; its induction argument is reproduced below since a
-- top-level reduction may only import the statement. Note H1 below is
-- logically equivalent to R2's H1: the excluded classes were already
-- vacuously resolved, and the gain is the proof of that. The H2 cut
-- is likewise small (it removes no prime-base instances). What is
-- new is the discharge of these cases:
--   * H1: for n % 32 = 12 or 20 the separation hypothesis is impossible
--     (every start coalesces in four steps with an even start), by the
--     classification of four-step coalescence for n = 8*d - 4 proved
--     below (merge_of_not_separated / h1_vacuous_of_mod32). So H1 only
--     remains for the other residue classes.
--   * H2: no-predecessor seeds are classified exactly
--     (h2_seed_classification): coprime b, n with z = n - b, or
--     gcd b n > 1 not dividing z. In the coprime case with
--     gcd b (n + 1) > 1 the seed merges in one step with an old seed
--     (h2_coprime_gcd_succ_gt_one), so H2 only remains when coprimality
--     forces gcd b (n + 1) = 1 (automatic for prime b).

namespace OMA.R_oeis_a177356_R6

open OMA.S_oeis_a177356

/-- Binary starts that still need to be handled by induction on the offset,
excluding the classes n % 32 = 12, 20 where separation is impossible. -/
def H1 : Prop :=
  ∀ n z : ℕ, 0 < n → n % 2 = 0 → n % 8 ≠ 2 → n % 32 ≠ 12 → n % 32 ≠ 20 →
    z < n → z % 2 = 1 →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y 4 ≠ rumorSeq 2 n z 4) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

/-- Higher bases, away from a multiple of the base, with no valid
predecessor, restricted by the exact classification of such seeds and
excluding the coprime case with gcd b (n + 1) > 1. -/
def H2 : Prop :=
  ∀ b n z : ℕ, 3 ≤ b → b ≤ n → ¬ b ∣ n + 1 → 0 < z → z < n →
    (∀ y < n - 1, (b * y) % n ≠ z) →
    ((Nat.Coprime b n ∧ z = n - b) ∨
      (1 < Nat.gcd b n ∧ ¬ Nat.gcd b n ∣ z)) →
    (Nat.Coprime b n → Nat.gcd b (n + 1) = 1) →
    ∃ m : ℕ, rumorSeq b n z m = 0

/-- The two-step state is `2 * (x₁ % (4*d-1))`. -/
theorem seq_two (d z : ℕ) (hd : 1 ≤ d) :
    rumorSeq 2 (8 * d - 4) z 2
      = 2 * (rumorSeq 2 (8 * d - 4) z 1 % (4 * d - 1)) := by
  change (2 * rumorSeq 2 (8 * d - 4) z 1) % (1 + 1 + (8 * d - 4)) = _
  rw [show 1 + 1 + (8 * d - 4) = 2 * (4 * d - 1) by omega,
    Nat.mul_mod_mul_left]

/-- The four-step state depends only on `r` in the two-step state `2*r`. -/
private theorem seq_four_of_two {d z r : ℕ} (hd : 1 ≤ d)
    (h : rumorSeq 2 (8 * d - 4) z 2 = 2 * r) :
    rumorSeq 2 (8 * d - 4) z 4 = (2 * ((4 * r) % (8 * d - 1))) % (8 * d) := by
  have h3 : rumorSeq 2 (8 * d - 4) z 3 = ((4 * r) % (8 * d - 1)) := by
    change (2 * rumorSeq 2 (8 * d - 4) z 2) % (2 + 1 + (8 * d - 4)) = ((4 * r) % (8 * d - 1))
    rw [h, show 2 + 1 + (8 * d - 4) = 8 * d - 1 by omega]
    rw [show 2 * (2 * r) = 4 * r by omega]
  change (2 * rumorSeq 2 (8 * d - 4) z 3) % (3 + 1 + (8 * d - 4)) = (2 * ((4 * r) % (8 * d - 1))) % (8 * d)
  rw [h3, show 3 + 1 + (8 * d - 4) = 8 * d by omega]

/-- Every `r ≤ 4*d-2` with `r % 4 ≠ 2` is realised at step two by an
even start `y < n`.  (The three cases `r % 4 = 0, 1, 3` use first-step
values `r`, `r + (4*d-1)`, `r` respectively.) -/
private theorem even_realize {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ 4 * d - 2)
    (hr4 : r % 4 ≠ 2) :
    ∃ y < 8 * d - 4, y % 2 = 0 ∧ rumorSeq 2 (8 * d - 4) y 2 = 2 * r := by
  have hcase : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 3 := by omega
  rcases hcase with h0 | h1 | h3
  · refine ⟨r / 2, by omega, by omega, ?_⟩
    rw [seq_two d _ hd]
    have hx1 : rumorSeq 2 (8 * d - 4) (r / 2) 1 = r := by
      change (2 * (r / 2)) % (0 + 1 + (8 * d - 4)) = r
      rw [show 2 * (r / 2) = r by omega,
        show 0 + 1 + (8 * d - 4) = 8 * d - 3 by omega,
        Nat.mod_eq_of_lt (by omega)]
    rw [hx1, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨(r + (4 * d - 1)) / 2, by omega, by omega, ?_⟩
    rw [seq_two d _ hd]
    have hx1 : rumorSeq 2 (8 * d - 4) ((r + (4 * d - 1)) / 2) 1
        = r + (4 * d - 1) := by
      change (2 * ((r + (4 * d - 1)) / 2)) % (0 + 1 + (8 * d - 4))
        = r + (4 * d - 1)
      rw [show 2 * ((r + (4 * d - 1)) / 2) = r + (4 * d - 1) by omega,
        show 0 + 1 + (8 * d - 4) = 8 * d - 3 by omega,
        Nat.mod_eq_of_lt (by omega)]
    rw [hx1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨(r + (8 * d - 3)) / 2, by omega, by omega, ?_⟩
    rw [seq_two d _ hd]
    have hx1 : rumorSeq 2 (8 * d - 4) ((r + (8 * d - 3)) / 2) 1 = r := by
      change (2 * ((r + (8 * d - 3)) / 2)) % (0 + 1 + (8 * d - 4)) = r
      rw [show 2 * ((r + (8 * d - 3)) / 2) = r + (8 * d - 3) by omega,
        show 0 + 1 + (8 * d - 4) = 8 * d - 3 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hx1, Nat.mod_eq_of_lt (by omega)]

/-- Conversely, an even start never has two-step parameter `r % 4 = 2`. -/
private theorem even_r_ne_two {d y r : ℕ} (hd : 1 ≤ d) (hy : y < 8 * d - 4)
    (hye : y % 2 = 0) (h : rumorSeq 2 (8 * d - 4) y 2 = 2 * r) :
    r % 4 ≠ 2 := by
  rw [seq_two d y hd] at h
  -- First-step value `x₁`, with `x₁ % 4 ∈ {0, 3}`.
  have hx1 : rumorSeq 2 (8 * d - 4) y 1 = (2 * y) % (8 * d - 3) := by
    change (2 * y) % (0 + 1 + (8 * d - 4)) = (2 * y) % (8 * d - 3)
    rw [show 0 + 1 + (8 * d - 4) = 8 * d - 3 by omega]
  generalize hx₁def : rumorSeq 2 (8 * d - 4) y 1 = x₁
  rw [hx₁def] at hx1 h
  have hx1lt : x₁ < 8 * d - 3 := by
    rw [hx1]; exact Nat.mod_lt _ (by omega)
  have hx1mod : x₁ % 4 = 0 ∨ x₁ % 4 = 3 := by
    rw [hx1]
    by_cases hc : 2 * y < 8 * d - 3
    · rw [Nat.mod_eq_of_lt hc]; left; omega
    · have h2 : (2 * y) % (8 * d - 3) = 2 * y - (8 * d - 3) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h2]; right; omega
  -- `r = x₁ % (4*d-1)`, and `x₁ < 2 * (4*d-1)`.
  have hr : r = x₁ % (4 * d - 1) := by omega
  have hrcases : (r = x₁ ∧ x₁ < 4 * d - 1)
      ∨ (r = x₁ - (4 * d - 1) ∧ 4 * d - 1 ≤ x₁) := by
    by_cases hc : x₁ < 4 * d - 1
    · left; exact ⟨by rw [hr, Nat.mod_eq_of_lt hc], hc⟩
    · right
      refine ⟨?_, by omega⟩
      rw [hr, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases hx1mod with hm | hm <;> rcases hrcases with ⟨hrr, _⟩ | ⟨hrr, _⟩ <;>
    omega

/-- The possible values of `(4*r) % (8*d-1)`: since `4*r < 2*(8*d-1)`, at most one
subtraction of the modulus occurs. -/
private theorem step3_cases {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ 4 * d - 2) :
    (((4 * r) % (8 * d - 1)) = 4 * r ∧ 4 * r < 8 * d - 1)
      ∨ (((4 * r) % (8 * d - 1)) = 4 * r - (8 * d - 1) ∧ 8 * d - 1 ≤ 4 * r) := by
  by_cases hc : 4 * r < 8 * d - 1
  · left; exact ⟨Nat.mod_eq_of_lt hc, hc⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem step3_lt {d r : ℕ} (hd : 1 ≤ d) : ((4 * r) % (8 * d - 1)) < 8 * d - 1 :=
  Nat.mod_lt _ (by omega)

/-- Partner existence: for `r % 4 = 2`, unless `r = 3*d - 1`, one of
`r ± d` (the genuine partner, shifting `(4*r) % (8*d-1)` by exactly `±4*d`, half
the next modulus `8*d`) has the same four-step state. -/
private theorem partner_forward {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ 4 * d - 2)
    (hr4 : r % 4 = 2) (hne : r ≠ 3 * d - 1) :
    ∃ r' ≤ 4 * d - 2, (r' = r + d ∨ (r' = r - d ∧ d ≤ r))
      ∧ (2 * ((4 * r') % (8 * d - 1))) % (8 * d) = (2 * ((4 * r) % (8 * d - 1))) % (8 * d) := by
  have hcases := step3_cases hd hr
  have hgap : ((4 * r) % (8 * d - 1)) ≤ 4 * d - 2 ∨ 4 * d ≤ ((4 * r) % (8 * d - 1)) := by
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rcases hgap with hle | hge
  · -- Genuine partner is `r + d`; it is in range unless `r = 3*d-1`.
    have hr' : r + d ≤ 4 * d - 2 := by
      rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    refine ⟨r + d, hr', Or.inl rfl, ?_⟩
    have hx3' : ((4 * (r + d)) % (8 * d - 1)) = ((4 * r) % (8 * d - 1)) + 4 * d := by
      show (4 * (r + d)) % (8 * d - 1) = ((4 * r) % (8 * d - 1)) + 4 * d
      rcases hcases with ⟨h, _⟩ | ⟨h, hge'⟩
      · rw [show 4 * (r + d) = ((4 * r) % (8 * d - 1)) + 4 * d by omega,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show 4 * (r + d) = (((4 * r) % (8 * d - 1)) + 4 * d) + (8 * d - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hx3', show 2 * (((4 * r) % (8 * d - 1)) + 4 * d) = 2 * ((4 * r) % (8 * d - 1)) + 8 * d by omega,
      Nat.add_mod_right]
  · -- Genuine partner is `r - d`, always in range.
    have hdr : d ≤ r := by
      rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    refine ⟨r - d, by omega, Or.inr ⟨rfl, hdr⟩, ?_⟩
    have hx3' : ((4 * (r - d)) % (8 * d - 1)) = ((4 * r) % (8 * d - 1)) - 4 * d := by
      show (4 * (r - d)) % (8 * d - 1) = ((4 * r) % (8 * d - 1)) - 4 * d
      rcases hcases with ⟨h, _⟩ | ⟨h, hge'⟩
      · rw [show 4 * (r - d) = ((4 * r) % (8 * d - 1)) - 4 * d by omega,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show 4 * (r - d) = (((4 * r) % (8 * d - 1)) - 4 * d) + (8 * d - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hx3']
    have h : 2 * ((4 * r) % (8 * d - 1)) = 2 * (((4 * r) % (8 * d - 1)) - 4 * d) + 8 * d := by omega
    conv_rhs => rw [h, Nat.add_mod_right]

/-- Partner uniqueness: equal four-step states force `r' ∈ {r, r+d, r-d}`,
with the sign determined by which side of the midpoint `((4 * r) % (8 * d - 1))` lies. -/
private theorem partner_converse {d r r' : ℕ} (hd : 1 ≤ d) (hr : r ≤ 4 * d - 2)
    (hr' : r' ≤ 4 * d - 2) (h : (2 * ((4 * r') % (8 * d - 1))) % (8 * d) = (2 * ((4 * r) % (8 * d - 1))) % (8 * d)) :
    r' = r ∨ (r' = r + d ∧ ((4 * r) % (8 * d - 1)) ≤ 4 * d - 2)
      ∨ (r' = r - d ∧ d ≤ r ∧ 4 * d ≤ ((4 * r) % (8 * d - 1))) := by
  have hc := step3_cases hd hr
  have hc' := step3_cases hd hr'
  have hlt := step3_lt (d := d) (r := r) hd
  have hlt' := step3_lt (d := d) (r := r') hd
  have hmod : ((2 * ((4 * r) % (8 * d - 1))) % (8 * d) = 2 * ((4 * r) % (8 * d - 1)) ∧ 2 * ((4 * r) % (8 * d - 1)) < 8 * d)
      ∨ ((2 * ((4 * r) % (8 * d - 1))) % (8 * d) = 2 * ((4 * r) % (8 * d - 1)) - 8 * d
        ∧ 8 * d ≤ 2 * ((4 * r) % (8 * d - 1))) := by
    by_cases hcc : 2 * ((4 * r) % (8 * d - 1)) < 8 * d
    · left; exact ⟨Nat.mod_eq_of_lt hcc, hcc⟩
    · right
      refine ⟨?_, by omega⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmod' : ((2 * ((4 * r') % (8 * d - 1))) % (8 * d) = 2 * ((4 * r') % (8 * d - 1)) ∧ 2 * ((4 * r') % (8 * d - 1)) < 8 * d)
      ∨ ((2 * ((4 * r') % (8 * d - 1))) % (8 * d) = 2 * ((4 * r') % (8 * d - 1)) - 8 * d
        ∧ 8 * d ≤ 2 * ((4 * r') % (8 * d - 1))) := by
    by_cases hcc : 2 * ((4 * r') % (8 * d - 1)) < 8 * d
    · left; exact ⟨Nat.mod_eq_of_lt hcc, hcc⟩
    · right
      refine ⟨?_, by omega⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases hc with ⟨h1, hb1⟩ | ⟨h1, hb1⟩ <;>
    rcases hc' with ⟨h2, hb2⟩ | ⟨h2, hb2⟩ <;>
    rcases hmod with ⟨h3, hb3⟩ | ⟨h3, hb3⟩ <;>
    rcases hmod' with ⟨h4, hb4⟩ | ⟨h4, hb4⟩ <;>
    omega

/-- The exceptional parameter `r = 3*d - 1`: its three-step state is
`4*d - 3`, three below the midpoint `4*d` of the next modulus `8*d`,
and its four-step state is `8*d - 6 = n - 2`. -/
private theorem exceptional {d : ℕ} (hd : 1 ≤ d) :
    ((4 * (3 * d - 1)) % (8 * d - 1)) = 4 * d - 3 ∧ (2 * ((4 * (3 * d - 1)) % (8 * d - 1))) % (8 * d) = 8 * d - 6 := by
  have h3 : ((4 * (3 * d - 1)) % (8 * d - 1)) = 4 * d - 3 := by
    rw [show 4 * (3 * d - 1) = (4 * d - 3) + (8 * d - 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h3, ?_⟩
  rw [h3, show 2 * (4 * d - 3) = 8 * d - 6 by omega,
    Nat.mod_eq_of_lt (by omega)]

/-- Main classification, merging direction.  For `n = 8*d-4` and any
start `z < n` with two-step parameter `r`, if `z` is not in the
separated regime `r % 4 = 2 ∧ (d % 4 = 0 ∨ (d % 4 = 1 ∧ r = 3*d-1))`,
then `z` coalesces in four steps with some even start `y < n`. -/
private theorem merge_of_not_separated {d z r : ℕ} (hd : 1 ≤ d) (_hz : z < 8 * d - 4)
    (hr : r ≤ 4 * d - 2) (h2 : rumorSeq 2 (8 * d - 4) z 2 = 2 * r)
    (hsep : ¬ (r % 4 = 2 ∧ (d % 4 = 0 ∨ (d % 4 = 1 ∧ r = 3 * d - 1)))) :
    ∃ y < 8 * d - 4, y % 2 = 0
      ∧ rumorSeq 2 (8 * d - 4) y 4 = rumorSeq 2 (8 * d - 4) z 4 := by
  by_cases hr4 : r % 4 = 2
  · -- Partner `r' = r ± d` has `r' % 4 ≠ 2` and the same four-step state.
    have hd4 : d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by
      by_contra hc
      exact hsep ⟨hr4, Or.inl (by omega)⟩
    have hne : r ≠ 3 * d - 1 := by
      intro he
      apply hsep
      refine ⟨hr4, Or.inr ⟨?_, he⟩⟩
      omega
    obtain ⟨r', hr'le, hr'eq, hx4⟩ := partner_forward hd hr hr4 hne
    have hr'4 : r' % 4 ≠ 2 := by
      rcases hr'eq with h | ⟨h, hdr⟩ <;> omega
    obtain ⟨y, hy, hye, hy2⟩ := even_realize hd hr'le hr'4
    exact ⟨y, hy, hye, by rw [seq_four_of_two hd hy2, seq_four_of_two hd h2, hx4]⟩
  · obtain ⟨y, hy, hye, hy2⟩ := even_realize hd hr hr4
    exact ⟨y, hy, hye, by rw [seq_four_of_two hd hy2, seq_four_of_two hd h2]⟩

/-- Main classification, separated direction: in the separated regime,
no even start coalesces with `z` in four steps. -/
private theorem no_merge_of_separated {d z r : ℕ} (hd : 1 ≤ d) (_hz : z < 8 * d - 4)
    (hr : r ≤ 4 * d - 2) (h2 : rumorSeq 2 (8 * d - 4) z 2 = 2 * r)
    (hsep : r % 4 = 2 ∧ (d % 4 = 0 ∨ (d % 4 = 1 ∧ r = 3 * d - 1))) :
    ∀ y < 8 * d - 4, y % 2 = 0 →
      rumorSeq 2 (8 * d - 4) y 4 ≠ rumorSeq 2 (8 * d - 4) z 4 := by
  intro y hy hye hmerge
  set ry := rumorSeq 2 (8 * d - 4) y 1 % (4 * d - 1) with hrydef
  have hy2 : rumorSeq 2 (8 * d - 4) y 2 = 2 * ry := seq_two d y hd
  have hrl : ry ≤ 4 * d - 2 := by
    have : ry < 4 * d - 1 := Nat.mod_lt _ (by omega)
    omega
  have hry4 : ry % 4 ≠ 2 := even_r_ne_two hd hy hye hy2
  have hx4 : (2 * ((4 * ry) % (8 * d - 1))) % (8 * d) = (2 * ((4 * r) % (8 * d - 1))) % (8 * d) := by
    rw [← seq_four_of_two hd hy2, ← seq_four_of_two hd h2]
    exact hmerge
  obtain ⟨hr4, hdcase⟩ := hsep
  rcases partner_converse hd hr hrl hx4 with h | ⟨h, -⟩ | ⟨h, hdr, hge⟩
  · omega
  · rcases hdcase with hd0 | ⟨hd1, hre⟩ <;> omega
  · rcases hdcase with hd0 | ⟨hd1, hre⟩
    · omega
    · have hexc := (exceptional hd).1
      rw [hre] at hge
      omega

/-- Corollary: for `n % 32 = 12` or `n % 32 = 20` (i.e. `d % 4 = 2` or
`3` in `n = 8*d-4`), the separation hypothesis of H1 is impossible:
every start coalesces in four steps with an even start.  Hence H1
holds vacuously for these `n`. -/
private theorem h1_vacuous_of_mod32 {n z : ℕ} (hn : n % 32 = 12 ∨ n % 32 = 20)
    (hz : z < n) (_hzodd : z % 2 = 1)
    (hsep : ∀ y < n, y % 2 = 0 → rumorSeq 2 n y 4 ≠ rumorSeq 2 n z 4) :
    ∃ m : ℕ, rumorSeq 2 n z m = 0 := by
  exfalso
  -- Write `n = 8*d - 4` with `d % 4 ∈ {2, 3}`.
  obtain ⟨d, hd, hdn, hd4⟩ :
      ∃ d, 1 ≤ d ∧ n = 8 * d - 4 ∧ (d % 4 = 2 ∨ d % 4 = 3) := by
    rcases hn with h | h
    · exact ⟨n / 32 * 4 + 2, by omega, by omega, by omega⟩
    · exact ⟨n / 32 * 4 + 3, by omega, by omega, by omega⟩
  subst hdn
  set r := rumorSeq 2 (8 * d - 4) z 1 % (4 * d - 1) with hrdef
  have h2 : rumorSeq 2 (8 * d - 4) z 2 = 2 * r := seq_two d z hd
  have hr : r ≤ 4 * d - 2 := by
    have : r < 4 * d - 1 := Nat.mod_lt _ (by omega)
    omega
  obtain ⟨y, hy, hye, hmerge⟩ := merge_of_not_separated hd hz hr h2 (by omega)
  exact hsep y hy hye hmerge

private theorem exists_predecessor_of_coprime {b n z : ℕ} (hn : 0 < n)
    (h : Nat.Coprime b n) (hz : z < n) :
    ∃ y < n, (b * y) % n = z := by
  haveI : NeZero n := ⟨by omega⟩
  let u := ZMod.unitOfCoprime b h
  refine ⟨((u⁻¹ : (ZMod n)ˣ) * (z : ZMod n)).val, ZMod.val_lt _, ?_⟩
  have h1 : (b : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) * (z : ZMod n)).val : ZMod n)
      = (z : ZMod n) := by
    rw [ZMod.natCast_val, ZMod.cast_id]
    have hb : (b : ZMod n) = (u : ZMod n) := (ZMod.coe_unitOfCoprime b h).symm
    rw [hb]; simp
  have h2 := congrArg ZMod.val h1
  rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast_of_lt hz] at h2
  exact h2

/-- Coprime multiplier is injective mod `n` on representatives `< n`. -/
private theorem predecessor_unique_of_coprime {b n y y' : ℕ} (hn : 0 < n)
    (h : Nat.Coprime b n) (hy : y < n) (hy' : y' < n)
    (heq : (b * y) % n = (b * y') % n) : y = y' := by
  haveI : NeZero n := ⟨by omega⟩
  have h1 : (b : ZMod n) * (y : ZMod n) = (b : ZMod n) * (y' : ZMod n) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact heq
  have hu : IsUnit (b : ZMod n) := (ZMod.isUnit_iff_coprime b n).mpr h
  have h2 : (y : ZMod n) = (y' : ZMod n) := hu.mul_left_cancel h1
  have h3 := congrArg ZMod.val h2
  rwa [ZMod.val_natCast_of_lt hy, ZMod.val_natCast_of_lt hy'] at h3

/-- The excluded predecessor `y = n - 1` maps to `n - b` when `0 < b < n`. -/
private theorem mul_pred_mod {b n : ℕ} (hb : 0 < b) (hbn : b < n) :
    (b * (n - 1)) % n = n - b := by
  have h1 : b * (n - 1) + b = b * n := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_right b (by omega)
  have hmod : b * (n - 1) + b ≡ (n - b) + b [MOD n] := by
    rw [h1, show n - b + b = n from by omega]
    exact Nat.ModEq.trans
      ((Nat.modEq_zero_iff_dvd).mpr (dvd_mul_left n b))
      ((Nat.modEq_zero_iff_dvd).mpr dvd_rfl).symm
  have h2 : b * (n - 1) ≡ n - b [MOD n] :=
    Nat.ModEq.add_right_cancel' b hmod
  rw [h2, Nat.mod_eq_of_lt (by omega)]

/-- If `¬ gcd b n ∣ z` then `z` has no predecessor at all (any `y`). -/
private theorem no_predecessor_of_not_dvd_gcd {b n z : ℕ}
    (hz : ¬ Nat.gcd b n ∣ z) (y : ℕ) : (b * y) % n ≠ z := by
  intro h
  apply hz
  have hdiv := Nat.div_add_mod (b * y) n
  rw [h] at hdiv
  have hd1 : Nat.gcd b n ∣ b * y := Dvd.dvd.mul_right (Nat.gcd_dvd_left b n) y
  have hd2 : Nat.gcd b n ∣ n * (b * y / n) :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_right b n) _
  obtain ⟨a, ha⟩ := hd1
  obtain ⟨c, hc⟩ := hd2
  have hz_eq : z = Nat.gcd b n * a - Nat.gcd b n * c := by omega
  rw [← Nat.mul_sub] at hz_eq
  exact ⟨a - c, hz_eq⟩

/-- If `gcd b n > 1` and `gcd b n ∣ z` (with `z < n`, `n ≥ 3`),
then `z` has a predecessor `y < n - 1` (in fact `y < n / gcd b n ≤ n / 2`). -/
private theorem exists_predecessor_of_gcd_dvd {b n z : ℕ} (hn : 3 ≤ n)
    (hd : 1 < Nat.gcd b n) (hz : z < n) (hdz : Nat.gcd b n ∣ z) :
    ∃ y < n - 1, (b * y) % n = z := by
  set d := Nat.gcd b n with hd_def
  have hdpos : 0 < d := by omega
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_left b n
  obtain ⟨n', hn'⟩ := Nat.gcd_dvd_right b n
  obtain ⟨z', hz'⟩ := hdz
  have hb'' : b = d * b' := hb'
  have hn'' : n = d * n' := hn'
  have hcop : Nat.Coprime b' n' := by
    have h1 : d = d * Nat.gcd b' n' := by
      calc d = Nat.gcd b n := hd_def
        _ = Nat.gcd (d * b') (d * n') := by rw [hb'', hn'']
        _ = d * Nat.gcd b' n' := Nat.gcd_mul_left d b' n'
    have h2 : d * Nat.gcd b' n' = d * 1 := by rw [← h1, Nat.mul_one]
    exact Nat.mul_left_cancel hdpos h2
  have hn'pos : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, Nat.mul_zero] at hn''; omega
    · exact h
  have hz'lt : z' < n' := by
    have h1 : d * z' < d * n' := by rw [← hz', ← hn'']; exact hz
    exact Nat.lt_of_mul_lt_mul_left h1
  obtain ⟨y, hy_lt, hy_eq⟩ :=
    exists_predecessor_of_coprime hn'pos hcop hz'lt
  refine ⟨y, ?_, ?_⟩
  · -- y < n' and 2 * n' ≤ d * n' = n, so y < n - 1 (as n ≥ 3)
    have h1 : 2 * n' ≤ n := by
      rw [hn'']
      exact Nat.mul_le_mul_right n' hd
    omega
  · calc (b * y) % n = (d * (b' * y)) % (d * n') := by
          rw [hb'', hn'', mul_assoc]
      _ = d * ((b' * y) % n') := Nat.mul_mod_mul_left d _ _
      _ = d * z' := by rw [hy_eq]
      _ = z := hz'.symm

/-- **Classification of H2 seeds.** Under the H2 hypotheses (except
`¬ b ∣ n + 1`, which is not needed), a no-predecessor seed is exactly of
one of two types. -/
private theorem h2_seed_classification {b n z : ℕ} (hb : 3 ≤ b) (hbn : b ≤ n)
    (hz0 : 0 < z) (hzn : z < n)
    (hnew : ∀ y < n - 1, (b * y) % n ≠ z) :
    (Nat.Coprime b n ∧ z = n - b) ∨
    (1 < Nat.gcd b n ∧ ¬ Nat.gcd b n ∣ z) := by
  by_cases hd : Nat.gcd b n = 1
  · left
    have hcop : Nat.Coprime b n := hd
    have hblt : b < n := by
      rcases eq_or_lt_of_le hbn with h | h
      · -- b = n and coprime forces n = 1, contradicting b ≥ 3
        have : Nat.gcd b n = n := by rw [← h]; exact Nat.gcd_self b
        omega
      · exact h
    obtain ⟨y, hy_lt, hy_eq⟩ :=
      exists_predecessor_of_coprime (by omega) hcop hzn
    have hy : y = n - 1 := by
      by_contra h
      exact hnew y (by omega) hy_eq
    refine ⟨hcop, ?_⟩
    rw [← hy_eq, hy, mul_pred_mod (by omega) hblt]
  · right
    have hdpos : 0 < Nat.gcd b n := Nat.gcd_pos_of_pos_right b (by omega)
    refine ⟨by omega, fun hdz => ?_⟩
    obtain ⟨y, hy_lt, hy_eq⟩ :=
      exists_predecessor_of_gcd_dvd (by omega) (by omega) hzn hdz
    exact hnew y hy_lt hy_eq

/-- Converse, coprime case: `z = n - b` indeed has no predecessor `y < n - 1`. -/
private theorem no_predecessor_coprime {b n : ℕ} (hb : 0 < b) (hbn : b < n)
    (hcop : Nat.Coprime b n) :
    ∀ y < n - 1, (b * y) % n ≠ n - b := by
  intro y hy h
  have hy_eq : y = n - 1 := by
    apply predecessor_unique_of_coprime (by omega) hcop (by omega) (by omega)
    rw [h, mul_pred_mod hb hbn]
  omega

/-- **Tail lemma.** Equal states at equal rows have equal futures. -/
private theorem rumorSeq_shift {b n n' z z' t t' : ℕ}
    (hrow : n + t = n' + t')
    (hstate : rumorSeq b n z t = rumorSeq b n' z' t') :
    ∀ k, rumorSeq b n z (t + k) = rumorSeq b n' z' (t' + k) := by
  intro k
  induction k with
  | zero => simpa using hstate
  | succ k ih =>
    have e1 : rumorSeq b n z (t + (k + 1))
        = (b * rumorSeq b n z (t + k)) % (t + k + 1 + n) := by
      rw [show t + (k + 1) = (t + k) + 1 from by omega]
      rfl
    have e2 : rumorSeq b n' z' (t' + (k + 1))
        = (b * rumorSeq b n' z' (t' + k)) % (t' + k + 1 + n') := by
      rw [show t' + (k + 1) = (t' + k) + 1 from by omega]
      rfl
    rw [e1, e2, ih]
    congr 1
    omega

/-- Termination transfers across a merger at a common row. -/
private theorem termination_of_merger {b n n' z z' t t' : ℕ}
    (hrow : n + t = n' + t')
    (hstate : rumorSeq b n z t = rumorSeq b n' z' t')
    (hterm : ∃ m, t' ≤ m ∧ rumorSeq b n' z' m = 0) :
    ∃ m, rumorSeq b n z m = 0 := by
  obtain ⟨m, hm, h0⟩ := hterm
  obtain ⟨k, rfl⟩ : ∃ k, m = t' + k := ⟨m - t', by omega⟩
  exact ⟨t + k, by rw [rumorSeq_shift hrow hstate k]; exact h0⟩

/-- **One-step merger.** If `z`'s first step equals the first step from a
seed `y < n` which itself has a predecessor `u < n - 1`, then termination of
every launch at row `n - 1` implies termination from `z` at row `n`. -/
private theorem one_step_merger {b n z y : ℕ} (hn : 1 < n) (hy : y < n)
    (hyold : ∃ u < n - 1, (b * u) % n = y)
    (hmerge : (b * y) % (n + 1) = (b * z) % (n + 1))
    (hprev : ∀ u < n - 1, ∃ m, rumorSeq b (n - 1) u m = 0) :
    ∃ m, rumorSeq b n z m = 0 := by
  obtain ⟨u, hu_lt, hu_eq⟩ := hyold
  -- z's orbit from step 1 equals u's orbit (row n-1) from step 2.
  have hstate : rumorSeq b n z 1 = rumorSeq b (n - 1) u 2 := by
    have e1 : rumorSeq b n z 1 = (b * z) % (n + 1) := by
      show (b * z) % (0 + 1 + n) = (b * z) % (n + 1)
      rw [show 0 + 1 + n = n + 1 from by omega]
    have e2 : rumorSeq b (n - 1) u 2 = (b * y) % (n + 1) := by
      show (b * rumorSeq b (n - 1) u 1) % (1 + 1 + (n - 1)) = (b * y) % (n + 1)
      have e3 : rumorSeq b (n - 1) u 1 = y := by
        show (b * u) % (0 + 1 + (n - 1)) = y
        rw [show 0 + 1 + (n - 1) = n from by omega]
        exact hu_eq
      rw [e3, show 1 + 1 + (n - 1) = n + 1 from by omega]
    rw [e1, e2, hmerge]
  obtain ⟨m, hm⟩ := hprev u hu_lt
  by_cases hm2 : 2 ≤ m
  · exact termination_of_merger (by omega) hstate ⟨m, hm2, hm⟩
  · -- m < 2: then y = 0, so z hits 0 in one step.
    have hm2' : m < 2 := by omega
    have hy0 : y = 0 := by
      interval_cases m
      · -- u = 0
        have hu0 : u = 0 := hm
        rw [← hu_eq, hu0]; simp
      · -- rumorSeq b (n-1) u 1 = y = 0
        have e3 : rumorSeq b (n - 1) u 1 = y := by
          show (b * u) % (0 + 1 + (n - 1)) = y
          rw [show 0 + 1 + (n - 1) = n from by omega]
          exact hu_eq
        rw [e3] at hm; exact hm
    refine ⟨1, ?_⟩
    have e1 : rumorSeq b n z 1 = (b * z) % (n + 1) := by
      show (b * z) % (0 + 1 + n) = (b * z) % (n + 1)
      rw [show 0 + 1 + n = n + 1 from by omega]
    rw [e1, ← hmerge, hy0]; simp

/-- Direct first-step hit. -/

private theorem h2_coprime_gcd_succ_gt_one {b n z : ℕ} (hb : 3 ≤ b) (hbn : b ≤ n)
    (hz0 : 0 < z) (hzn : z < n)
    (hnew : ∀ y < n - 1, (b * y) % n ≠ z)
    (hcop : Nat.Coprime b n) (hd' : 1 < Nat.gcd b (n + 1))
    (hprev : ∀ u < n - 1, ∃ m, rumorSeq b (n - 1) u m = 0) :
    ∃ m, rumorSeq b n z m = 0 := by
  have hblt : b < n := by
    rcases eq_or_lt_of_le hbn with h | h
    · have : Nat.gcd b n = n := by rw [← h]; exact Nat.gcd_self b
      have : n = 1 := by rw [← this]; exact hcop
      omega
    · exact h
  -- z is the unique newborn seed
  have hz_eq : z = n - b := by
    rcases h2_seed_classification hb hbn hz0 hzn hnew with ⟨-, h⟩ | ⟨h1, -⟩
    · exact h
    · rw [hcop] at h1; omega
  set d := Nat.gcd b (n + 1) with hd_def
  set s := (n + 1) / d with hs_def
  have hdpos : 0 < d := by omega
  have hdvd_b : d ∣ b := Nat.gcd_dvd_left b (n + 1)
  have hdvd_n1 : d ∣ n + 1 := Nat.gcd_dvd_right b (n + 1)
  have hn1_eq : n + 1 = d * s := (Nat.mul_div_cancel' hdvd_n1).symm
  have hspos : 0 < s :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_n1) hdpos
  have hslt : s < n + 1 := by
    rw [hn1_eq]
    have : 1 * s < d * s := Nat.mul_lt_mul_right hspos |>.mpr (by omega)
    omega
  have hbs : (n + 1) ∣ b * s := by
    obtain ⟨c, hc⟩ := hdvd_b
    refine ⟨c, ?_⟩
    rw [hc, hn1_eq]; ring
  -- candidate alternate predecessors
  have key : ∀ t : ℕ, (b * ((z + t * s) % (n + 1))) % (n + 1)
      = (b * z) % (n + 1) := by
    intro t
    have h1 : (b * ((z + t * s) % (n + 1))) % (n + 1)
        = (b * (z + t * s)) % (n + 1) := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1]
    obtain ⟨c, hc⟩ := hbs
    have h2 : b * (z + t * s) = b * z + (t * c) * (n + 1) := by
      have : b * (t * s) = (t * c) * (n + 1) := by
        calc b * (t * s) = t * (b * s) := by ring
          _ = t * ((n + 1) * c) := by rw [hc]
          _ = (t * c) * (n + 1) := by ring
      calc b * (z + t * s) = b * z + b * (t * s) := by ring
        _ = b * z + (t * c) * (n + 1) := by rw [this]
    rw [h2, Nat.add_mul_mod_self_right]
  have hne_z : ∀ t : ℕ, t * s < n + 1 → t ≠ 0 →
      (z + t * s) % (n + 1) ≠ z := by
    intro t ht ht0 h
    have hmod : (z + t * s) % (n + 1) = z % (n + 1) := by
      rw [h, Nat.mod_eq_of_lt (by omega)]
    have hdvd : n + 1 ∣ t * s := by
      have := (Nat.modEq_iff_dvd' (by omega : z ≤ z + t * s)).mp
        (Nat.ModEq.symm hmod)
      simpa using this
    have hle : n + 1 ≤ t * s :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero ht0) hspos) hdvd
    omega
  -- choose t ∈ {1, 2} with candidate < n and ≠ z
  obtain ⟨t, ht_pos, ht_le, hy_lt, hy_ne⟩ :
      ∃ t, 0 < t ∧ t * s < n + 1 ∧ (z + t * s) % (n + 1) < n ∧
        (z + t * s) % (n + 1) ≠ z := by
    by_cases h1 : (z + 1 * s) % (n + 1) < n
    · exact ⟨1, by omega, by simpa using hslt, h1,
        hne_z 1 (by simpa using hslt) (by norm_num)⟩
    · have hy1 : (z + 1 * s) % (n + 1) = n := by
        have := Nat.mod_lt (z + 1 * s) (show 0 < n + 1 by omega)
        omega
      by_cases hd2 : d = 2
      · -- Then s = (n+1)/2 and z + s ≡ n (mod n+1) forces b = s, so
        -- b ∣ n + 1 and b ∣ gcd b (n+1) = 2, contradicting b ≥ 3.
        exfalso
        have h2s : 2 * s = n + 1 := by rw [hn1_eq, hd2]
        have hzs : z + s = n := by
          have hmod := hy1
          simp only [one_mul] at hmod
          have hdiv := Nat.div_add_mod (z + s) (n + 1)
          rw [hmod] at hdiv
          have hq : (z + s) / (n + 1) < 2 := by
            rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n + 1)]
            omega
          interval_cases hq' : (z + s) / (n + 1) <;> omega
        have hbn1 : n + 1 = 2 * b := by omega
        have hb_dvd : b ∣ d := by
          rw [hd_def]
          exact Nat.dvd_gcd dvd_rfl (by rw [hbn1]; exact ⟨2, by ring⟩)
        have : b ≤ 2 := by
          have := Nat.le_of_dvd (by omega) hb_dvd
          omega
        omega
      · -- d ≥ 3: use t = 2; candidate ≠ n since it differs from t = 1 value
        have hd3 : 3 ≤ d := by omega
        have h2s_lt : 2 * s < n + 1 := by
          rw [hn1_eq]
          have : 2 * s < d * s :=
            (Nat.mul_lt_mul_right hspos).mpr (by omega)
          omega
        refine ⟨2, by omega, h2s_lt, ?_, hne_z 2 h2s_lt (by norm_num)⟩
        have hlt := Nat.mod_lt (z + 2 * s) (show 0 < n + 1 by omega)
        by_contra hcon
        push Not at hcon
        have hy2 : (z + 2 * s) % (n + 1) = n := by omega
        -- (z + 2s) ≡ (z + s) (mod n+1) would give n+1 ∣ s, impossible
        have hmod : (z + 2 * s) % (n + 1) = (z + 1 * s) % (n + 1) := by
          rw [hy2, hy1]
        have hdvd : n + 1 ∣ s := by
          have hle : z + 1 * s ≤ z + 2 * s := by omega
          have := (Nat.modEq_iff_dvd' hle).mp (Nat.ModEq.symm hmod)
          have heq : z + 2 * s - (z + 1 * s) = s := by omega
          rwa [heq] at this
        have := Nat.le_of_dvd hspos hdvd
        omega
  set y := (z + t * s) % (n + 1) with hy_def
  -- y is old: it has a predecessor u < n - 1 (unique newborn is z = n - b)
  have hyold : ∃ u < n - 1, (b * u) % n = y := by
    obtain ⟨u, hu_lt, hu_eq⟩ :=
      exists_predecessor_of_coprime (by omega) hcop hy_lt
    refine ⟨u, ?_, hu_eq⟩
    by_contra hcon
    push Not at hcon
    have hu : u = n - 1 := by omega
    rw [hu, mul_pred_mod (by omega) hblt] at hu_eq
    exact hy_ne (by rw [← hu_eq, hz_eq])
  exact one_step_merger (by omega) hy_lt hyold (key t) hprev

theorem restart (b n z j k : ℕ) :
    rumorSeq b (n + j) (rumorSeq b n z j) k = rumorSeq b n z (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (b * rumorSeq b (n + j) (rumorSeq b n z j) k) % (k + 1 + (n + j)) =
        (b * rumorSeq b n z (j + k)) % (j + k + 1 + n)
      rw [ih, show k + 1 + (n + j) = j + k + 1 + n by omega]

private theorem zero_stays (b n k : ℕ) : rumorSeq b n 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rumorSeq, ih]

private theorem hit_from_tail {b n z j : ℕ}
    (h : ∃ k : ℕ, rumorSeq b (n + j) (rumorSeq b n z j) k = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨j + k, (restart b n z j k).symm.trans hk⟩

private theorem tail_hits {b n z : ℕ} (j : ℕ) (h : ∃ m : ℕ, rumorSeq b n z m = 0) :
    ∃ k : ℕ, rumorSeq b (n + j) (rumorSeq b n z j) k = 0 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [restart, Nat.add_comm j m, ← restart, hm, zero_stays]

private theorem hit_of_merge {b n z y j : ℕ}
    (h : rumorSeq b n z j = rumorSeq b n y j) (hy : ∃ m : ℕ, rumorSeq b n y m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  apply hit_from_tail (j := j)
  rw [h]
  exact tail_hits j hy

private theorem at_base_modulus {b n z : ℕ} (h : n < b) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b - n ≠ 0 by omega)
  refine ⟨k + 1, ?_⟩
  change (b * rumorSeq b n z k) % (k + 1 + n) = 0
  rw [show k + 1 + n = b by omega, Nat.mul_mod_right]

private theorem prior_start {b n z y : ℕ} (hn : 0 < n) (hy : y < n - 1)
    (heq : (b * y) % n = z)
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  have h := tail_hits 1 (ih (n - 1) (by omega) y hy)
  have hm : n - 1 + 1 = n := by omega
  rw [show rumorSeq b (n - 1) y 1 = z by
    change (b * y) % (1 + (n - 1)) = z
    rwa [Nat.add_comm 1, hm], hm] at h
  exact h

private theorem aligned_offset {b n z : ℕ} (hb : 2 ≤ b) (hn : b ≤ n) (hz : z < n)
    (hex : b ≠ 2 ∨ n ≠ 3) (ha : b ∣ n + 1)
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨d, hd⟩ := ha
  have hd2 : 2 ≤ d := by
    by_contra hh
    have hc : d = 0 ∨ d = 1 := by omega
    rcases hc with rfl | rfl
    · simp at hd
    · simp at hd; omega
  have hperiod : d ≤ n - b := by
    by_cases hh : 3 ≤ d
    · have hm := Nat.mul_le_mul_right (d - 1) hb
      have hsplit : b * d = b * (d - 1) + b := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    · have he : d = 2 := by omega
      subst d
      rw [Nat.mul_two] at hd
      omega
  have hlast : (b * (n - 1)) % n = n - b := by
    have hm : b * (n - 1) = (n - b) + n * (b - 1) := by
      have hmul : b ≤ n * b := by
        simpa using Nat.mul_le_mul_right b (show 1 ≤ n by omega)
      have hmul' : n ≤ n * b := by
        simpa using Nat.mul_le_mul_left n (show 1 ≤ b by omega)
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.mul_comm b n]
      generalize n * b = p at hmul hmul' ⊢
      omega
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have ordinary (x : ℕ) (hx : x < n) (hne : x ≠ n - b) :
      ∃ m : ℕ, rumorSeq b n x m = 0 := by
    -- The factor d of n + 1 inverts multiplication by b modulo n.
    let y := (d * x) % n
    have hy : y < n := Nat.mod_lt _ (by omega)
    have heq : (b * y) % n = x := by
      dsimp only [y]
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← hd, Nat.add_mul, Nat.one_mul,
        Nat.add_mod, Nat.mul_mod_right]
      simpa using Nat.mod_eq_of_lt hx
    have hy' : y < n - 1 := by
      by_contra hh
      have he : y = n - 1 := by omega
      exact hne (heq.symm.trans (he ▸ hlast))
    exact prior_start (by omega) hy' heq ih
  by_cases he : z = n - b
  -- The sole excluded predecessor is n - 1. At the next step, reduce
  -- the exceptional starting value modulo d to join an ordinary orbit.
  · let x := z % d
    have hx : x < d := Nat.mod_lt _ (by omega)
    apply hit_of_merge (j := 1) (y := x)
    · change (b * z) % (1 + n) = (b * (z % d)) % (1 + n)
      rw [Nat.add_comm 1 n, hd, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    · exact ordinary x (by omega) (by omega)
  · exact ordinary z hz he

private theorem binary_even_start {n z : ℕ} (hn : 2 ≤ n) (hz : z < n) (he : z % 2 = 0)
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) :
    ∃ m : ℕ, rumorSeq 2 n z m = 0 := by
  refine prior_start (y := z / 2) (by omega) (by omega) ?_ ih
  rw [show 2 * (z / 2) = z by omega, Nat.mod_eq_of_lt hz]

private theorem two_step_even_preimage (h r : ℕ) (hh : 1 ≤ h) (hr : r < 4 * h + 2)
    (hne : r ≠ 4 * h - 1) :
    ∃ s < 8 * h + 2, s % 2 = 0 ∧ rumorSeq 2 (8 * h + 2) s 2 = 2 * r := by
  -- At the intermediate modulus 8h + 3, even starts yield residues
  -- congruent to 0 or 1 modulo 4. Either r or r + (4h + 2) works.
  have realize (y : ℕ) (hy : y = r ∨ y = r + (4 * h + 2))
      (hgood : (y % 4 = 0 ∧ y ≤ 8 * h) ∨ (y % 4 = 1 ∧ y ≤ 8 * h - 3)) :
      ∃ s < 8 * h + 2, s % 2 = 0 ∧ rumorSeq 2 (8 * h + 2) s 2 = 2 * r := by
    have hout : (2 * y) % (8 * h + 4) = 2 * r := by
      rcases hy with hr' | hr'
      · rw [hr', Nat.mod_eq_of_lt (by omega)]
      · rw [hr', show 2 * (r + (4 * h + 2)) = 2 * r + (8 * h + 4) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have finish (s : ℕ) (hs : s < 8 * h + 2) (he : s % 2 = 0)
        (hm : (2 * s) % (8 * h + 3) = y) :
        ∃ s < 8 * h + 2, s % 2 = 0 ∧ rumorSeq 2 (8 * h + 2) s 2 = 2 * r := by
      refine ⟨s, hs, he, ?_⟩
      change (2 * ((2 * s) % (1 + (8 * h + 2)))) % (2 + (8 * h + 2)) = 2 * r
      rwa [show 1 + (8 * h + 2) = 8 * h + 3 by omega,
        show 2 + (8 * h + 2) = 8 * h + 4 by omega, hm]
    rcases hgood with ⟨hmod, hylt⟩ | ⟨hmod, hylt⟩
    · refine finish (2 * (y / 4)) (by omega) (by omega) ?_
      rw [show 2 * (2 * (y / 4)) = y by omega, Nat.mod_eq_of_lt (by omega)]
    · refine finish (2 * ((y + (8 * h + 3)) / 4)) (by omega) (by omega) ?_
      rw [show 2 * (2 * ((y + (8 * h + 3)) / 4)) = y + (8 * h + 3) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hcases : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact realize r (Or.inl rfl) (Or.inl ⟨h0, by omega⟩)
  · exact realize r (Or.inl rfl) (Or.inr ⟨h1, by omega⟩)
  · exact realize (r + (4 * h + 2)) (Or.inr rfl) (Or.inl ⟨by omega, by omega⟩)
  · exact realize (r + (4 * h + 2)) (Or.inr rfl) (Or.inr ⟨by omega, by omega⟩)

private theorem binary_eight_plus_two (h z : ℕ) (hh : 3 ≤ h)
    (ih : ∀ k < 8 * h + 2, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) :
    ∃ m : ℕ, rumorSeq 2 (8 * h + 2) z m = 0 := by
  let r := rumorSeq 2 (8 * h + 2) z 1 % (4 * h + 2)
  have hr : r < 4 * h + 2 := Nat.mod_lt _ (by omega)
  have hstep : rumorSeq 2 (8 * h + 2) z 2 = 2 * r := by
    change (2 * rumorSeq 2 (8 * h + 2) z 1) % (2 + (8 * h + 2)) = 2 * r
    rw [show 2 + (8 * h + 2) = 2 * (4 * h + 2) by omega, Nat.mul_mod_mul_left]
  by_cases hne : r = 4 * h - 1
  -- The exceptional image 8h - 2 at step two merges at step four with
  -- the already covered image 2(h - 3) from step two.
  · obtain ⟨s, hs, he, hstep'⟩ := two_step_even_preimage h (h - 3) (by omega)
      (by omega) (by omega)
    have hmerge : rumorSeq 2 (8 * h + 2) z 4 = rumorSeq 2 (8 * h + 2) s 4 := by
      change (2 * ((2 * rumorSeq 2 (8 * h + 2) z 2) % (3 + (8 * h + 2)))) %
          (4 + (8 * h + 2)) =
        (2 * ((2 * rumorSeq 2 (8 * h + 2) s 2) % (3 + (8 * h + 2)))) %
          (4 + (8 * h + 2))
      rw [hstep, hstep', hne,
        show 2 * (2 * (4 * h - 1)) = (8 * h - 9) + (3 + (8 * h + 2)) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show 8 * h - 9 < 3 + (8 * h + 2) by omega),
        Nat.mod_eq_of_lt (show 2 * (2 * (h - 3)) < 3 + (8 * h + 2) by omega),
        show 2 * (8 * h - 9) = 2 * (2 * (2 * (h - 3))) + (4 + (8 * h + 2)) by omega,
        Nat.add_mod_right]
    exact hit_of_merge hmerge (binary_even_start (by omega) hs he ih)
  · obtain ⟨s, hs, he, hstep'⟩ := two_step_even_preimage h r (by omega) hr hne
    exact hit_of_merge (hstep.trans hstep'.symm) (binary_even_start (by omega) hs he ih)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem small_binary (n z : ℕ) (hz : z < n)
    (hn : n = 2 ∨ n = 3 ∨ n = 10 ∨ n = 18) :
    ∃ m : ℕ, rumorSeq 2 n z m = 0 := by
  rcases hn with rfl | rfl | rfl | rfl
  · interval_cases z <;> exact ⟨2, by decide⟩
  · interval_cases z <;> exact ⟨5, by decide⟩
  · interval_cases z <;> exact ⟨382, by decide⟩
  · interval_cases z <;> exact ⟨374, by decide⟩

private theorem binary_normalized (hyp : H1) (n z : ℕ) (hz : z < n) :
    ∃ m : ℕ, rumorSeq 2 n z m = 0 := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
      by_cases hsmall : n = 2 ∨ n = 3 ∨ n = 10 ∨ n = 18
      · exact small_binary n z hz hsmall
      by_cases hn : n < 2
      · exact at_base_modulus hn
      by_cases halign : 2 ∣ n + 1
      · exact aligned_offset (by omega) (by omega) hz (Or.inr (by omega)) halign ih
      by_cases hclass : n % 8 = 2
      · obtain ⟨h, rfl⟩ : ∃ h, n = 8 * h + 2 := ⟨n / 8, by omega⟩
        exact binary_eight_plus_two h z (by omega) ih
      by_cases he : z % 2 = 0
      · exact binary_even_start (by omega) hz he ih
      by_cases hp : ∃ y < n, y % 2 = 0 ∧ rumorSeq 2 n y 4 = rumorSeq 2 n z 4
      · obtain ⟨y, hy, heven, hmerge⟩ := hp
        exact hit_of_merge hmerge.symm (binary_even_start (by omega) hy heven ih)
      · by_cases h32 : n % 32 = 12 ∨ n % 32 = 20
        · exact h1_vacuous_of_mod32 h32 hz (by omega)
            (fun y hy heven hmerge => hp ⟨y, hy, heven, hmerge⟩)
        · exact hyp n z (by omega) (by omega) hclass
            (fun h => h32 (Or.inl h)) (fun h => h32 (Or.inr h)) hz (by omega)
            (fun y hy heven hmerge => hp ⟨y, hy, heven, hmerge⟩)

private theorem higher_normalized (hyp : H2) {b : ℕ} (hb : 3 ≤ b)
    (n z : ℕ) (hz : z < n) : ∃ m : ℕ, rumorSeq b n z m = 0 := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
      by_cases hn : n < b
      · exact at_base_modulus hn
      by_cases hz0 : z = 0
      · exact ⟨0, hz0⟩
      by_cases ha : b ∣ n + 1
      · exact aligned_offset (by omega) (by omega) hz (Or.inl (by omega)) ha ih
      by_cases hp : ∃ y < n - 1, (b * y) % n = z
      · obtain ⟨y, hy, heq⟩ := hp
        exact prior_start (by omega) hy heq ih
      · have hnew : ∀ y < n - 1, (b * y) % n ≠ z :=
          fun y hy heq => hp ⟨y, hy, heq⟩
        by_cases hcopcase : Nat.Coprime b n ∧ 1 < Nat.gcd b (n + 1)
        · exact h2_coprime_gcd_succ_gt_one hb (by omega) (by omega) hz hnew
            hcopcase.1 hcopcase.2 (fun u hu => ih (n - 1) (by omega) u hu)
        · refine hyp b n z hb (by omega) ha (by omega) hz hnew
            (h2_seed_classification hb (by omega) (by omega) hz hnew) ?_
          intro hcop
          have hpos : 0 < Nat.gcd b (n + 1) :=
            Nat.gcd_pos_of_pos_left _ (by omega)
          have hnot : ¬ 1 < Nat.gcd b (n + 1) :=
            fun h => hcopcase ⟨hcop, h⟩
          omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 b n z hb hn
  have hnorm : rumorSeq b n z 1 < n + 1 := by
    change (b * z) % (1 + n) < n + 1
    rw [Nat.add_comm 1]
    exact Nat.mod_lt _ (by omega)
  apply hit_from_tail (j := 1)
  by_cases he : b = 2
  · subst b
    exact binary_normalized h1 _ _ hnorm
  · exact higher_normalized h2 (by omega) _ _ hnorm

end OMA.R_oeis_a177356_R6
