import OMAReductions.R_oeis_a257879_R1_H2_R1
import Mathlib

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1 OMA.R_oeis_a257879_R1_H2_R1

/-! ### Part 1: Triangular numbers and 1-wrap analytic theorem (m ≥ b(b+1)/2 + 1) -/

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  unfold tri
  have h : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  omega

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  have h1 := two_mul_tri (n + 1)
  have h2 := two_mul_tri n
  nlinarith

private lemma tri_mono {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j := by
  have h1 := two_mul_tri i
  have h2 := two_mul_tri j
  nlinarith

private lemma exists_m (a : ℕ) (ha : 0 < a) : ∃ m : ℕ, tri m < a ∧ a ≤ tri (m + 1) := by
  classical
  have hex : ∃ n : ℕ, a ≤ tri (n + 1) := by
    refine ⟨a, ?_⟩
    have := two_mul_tri (a + 1)
    nlinarith
  let m := Nat.find hex
  refine ⟨m, ?_, Nat.find_spec hex⟩
  by_cases hm : m = 0
  · rw [hm]; simp [tri, ha]
  · have hnot := Nat.find_min hex (show m - 1 < m by omega)
    rw [show m - 1 + 1 = m by omega] at hnot
    omega

private lemma le_sqrt_two_mul {m a : ℕ} (h : tri m < a) : m ≤ Nat.sqrt (2 * a) := by
  apply Nat.le_sqrt.mpr
  have := two_mul_tri m
  nlinarith

private lemma sum_Ioo_eq (b : ℕ) : ∑ i ∈ Finset.Ioo 0 b, i = b * (b - 1) / 2 := by
  have hsub : Finset.Ioo 0 b ⊆ Finset.range b := by
    intro i hi; simp only [Finset.mem_Ioo, Finset.mem_range] at hi ⊢; exact hi.2
  have heq : ∑ i ∈ Finset.Ioo 0 b, i = ∑ i ∈ Finset.range b, i := by
    apply Finset.sum_subset hsub
    intro i hi hnot
    simp only [Finset.mem_range, Finset.mem_Ioo, not_and_or, not_lt] at hi hnot
    omega
  rw [heq, Finset.sum_range_id]

private lemma sum_subset_Ioo_le {b : ℕ} {U : Finset ℕ} (hU : U ⊆ Finset.Ioo 0 b) :
    U.sum id ≤ b * (b - 1) / 2 := by
  have h1 := Finset.sum_le_sum_of_subset (f := id) hU
  change U.sum id ≤ ∑ i ∈ Finset.Ioo 0 b, i at h1
  rw [sum_Ioo_eq] at h1
  exact h1

private lemma half_sub_add_lt {b m : ℕ} (hm : b * (b + 1) / 2 + 1 ≤ m) :
    b * (b - 1) / 2 + b < m := by
  cases b with
  | zero => omega
  | succ b =>
    have ht1 := two_mul_tri (b + 1)
    have ht2 := two_mul_tri b
    unfold tri at ht1 ht2
    have heq : (b + 1) * (b + 1 + 1) = (b + 1) * b + 2 * (b + 1) := by ring
    simp only [Nat.add_sub_cancel] at hm ⊢
    omega

private lemma dSeq_step (a : ℕ) (d : ℤ) (t : ℕ) (v : ℕ) (e : ℤ)
    (hs : step (state a d t) = (v :: (state a d t).1, e :: (state a d t).2)) :
    dSeq a d (t + 2) = e := by
  have hst : state a d (t + 1) = (v :: (state a d t).1, e :: (state a d t).2) := hs
  rw [dSeq_eq a d (t + 2) (t + 2) le_rfl]
  rw [show t + 2 - 1 = t + 1 by omega, snd_getD_le a d (t + 1) (t + 2) (t + 1) (by omega) (by omega)]
  rw [hst, List.reverse_cons]
  have hlen : (state a d t).2.reverse.length = t + 1 := by
    rw [List.length_reverse, (inv a d t).2.2.2.1]
  rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
  simp [hlen]

private lemma phase1 (a : ℕ) (d : ℤ) (hd : 0 ≤ d) (m : ℕ) (hm : tri m < a) :
    ∀ t ≤ m,
      (state a d t).1.getD 0 0 = a - tri t ∧
      (∀ v ∈ (state a d t).1, a - tri t ≤ v) ∧
      (∀ v ∈ (state a d t).1, v = a - tri t ∨ a - tri (t - 1) ≤ v) ∧
      (∀ z : ℤ, z ∈ (state a d t).2 ↔ z = d ∨ ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ z = -(i : ℤ)) ∧
      (∀ v ∈ (state a d t).1, ∃ j : ℕ, j ≤ t ∧ v = a - tri j) := by
  intro t ht
  induction t with
  | zero =>
    simp [state, tri]
  | succ t ih =>
    obtain ⟨hhead, hge, _, hD, hAmem⟩ := ih (by omega)
    have htri_lt : tri (t + 1) < a := lt_of_le_of_lt (tri_mono ht) hm
    have htri_s : tri (t + 1) = tri t + (t + 1) := tri_succ t
    set A := (state a d t).1
    set D := (state a d t).2
    set x := A.getD 0 0
    have hx_eq : x = a - tri t := hhead
    have hv_notD : ((x - (t + 1) : ℕ) : ℤ) - (x : ℤ) ∉ D := by
      rw [hD]; rintro (heq | ⟨i, hi1, hit, heq⟩) <;> omega
    have hv_notA : x - (t + 1) ∉ A := fun hmem => by have := hge _ hmem; omega
    have hg : Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - (x : ℤ)) ∉ D ∧ v ∉ A) (x - 1) =
        x - (t + 1) := by
      apply Nat.findGreatest_eq_iff.mpr
      refine ⟨by omega, fun _ => ⟨by omega, hv_notD, hv_notA⟩, ?_⟩
      intro v hv_gt hv_le' hP
      apply hP.2.1; rw [hD]; right
      exact ⟨x - v, by omega, by omega, by omega⟩
    have hst : state a d (t + 1) = ((x - (t + 1)) :: A, (-((t + 1 : ℕ) : ℤ)) :: D) := by
      change step (A, D) = _; unfold step; simp only
      change (if Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - (x : ℤ)) ∉ D ∧ v ∉ A) (x - 1) ≠ 0
        then _ else _) = _
      rw [hg, if_pos (by omega), show ((x - (t + 1) : ℕ) : ℤ) - (x : ℤ) = -((t + 1 : ℕ) : ℤ) by omega]
    rw [hst]
    have hx_new : x - (t + 1) = a - tri (t + 1) := by omega
    refine ⟨by simp [hx_new], ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · have := hge v hv; omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · left; exact hx_new
      · right; have := hge v hv; simp only [Nat.add_sub_cancel]; omega
    · intro z; rw [List.mem_cons, hD]
      constructor
      · rintro (rfl | rfl | ⟨i, hi1, hit, rfl⟩)
        · right; exact ⟨t + 1, by omega, by omega, rfl⟩
        · left; rfl
        · right; exact ⟨i, hi1, by omega, rfl⟩
      · rintro (rfl | ⟨i, hi1, hit, rfl⟩)
        · right; left; rfl
        · by_cases hi : i = t + 1
          · left; simp [hi]
          · right; right; exact ⟨i, hi1, by omega, rfl⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨t + 1, le_rfl, hx_new⟩
      · obtain ⟨j, hj, hvj⟩ := hAmem v hv
        exact ⟨j, by omega, hvj⟩

private lemma step_eq_step2 (A : List ℕ) (D : List ℤ) (m : ℕ)
    (hx : A.getD 0 0 ≤ m + 1)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ m → -(i : ℤ) ∈ D) :
    step (A, D) =
      ((A.getD 0 0 + sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ A.getD 0 0 + h ∉ A}) :: A,
        ((sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ A.getD 0 0 + h ∉ A} : ℕ) : ℤ) :: D) := by
  unfold step; simp only
  set x := A.getD 0 0
  have hg : Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - (x : ℤ)) ∉ D ∧ v ∉ A) (x - 1) = 0 := by
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro v hv1 hv2 hP
    apply hP.2.1
    have hmem := hD (x - v) (by omega) (by omega)
    rwa [show ((v : ℤ) - (x : ℤ)) = -((x - v : ℕ) : ℤ) by omega]
  change (if Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - (x : ℤ)) ∉ D ∧ v ∉ A) (x - 1) ≠ 0
    then _ else _) = _
  rw [hg, if_neg (by omega)]

private lemma step2_spec (A : List ℕ) (D : List ℤ) (x b : ℕ)
    (hb : 0 < b) (hDb : (b : ℤ) ∉ D) (hAb : x + b ∉ A) :
    let h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A}
    0 < h ∧ h ≤ b ∧ (h : ℤ) ∉ D ∧ x + h ∉ A := by
  intro h
  have hmem : b ∈ {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A} := ⟨hb, hDb, hAb⟩
  have hle : h ≤ b := Nat.sInf_le hmem
  have hs := Nat.sInf_mem ⟨b, hmem⟩
  exact ⟨hs.1, hle, hs.2.1, hs.2.2⟩

private lemma phase_after (a : ℕ) (d : ℤ) (b m x_m : ℕ)
    (hb : 0 < b) (hxm_le : x_m ≤ m + 1) (hm : b * (b + 1) / 2 + 1 ≤ m) :
    ∀ (rem t : ℕ) (U : Finset ℕ),
      rem = b - 1 - U.card →
      U ⊆ Finset.Ioo 0 b →
      (state a d t).1.getD 0 0 = x_m + U.sum id - (m + 1) →
      m + 1 ≤ x_m + U.sum id →
      (∀ v ∈ (state a d t).1, v ≤ (state a d t).1.getD 0 0 ∨ x_m ≤ v) →
      (∀ i : ℕ, 1 ≤ i → i ≤ m → -(i : ℤ) ∈ (state a d t).2) →
      (∀ p : ℕ, 0 < p → p < b → (p : ℤ) ≠ d → ((p : ℤ) ∈ (state a d t).2 ↔ p ∈ U)) →
      (b : ℤ) ∉ (state a d t).2 →
      t + rem ≤ m + b →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ m + b + 2 ∧ dSeq a d j = (b : ℤ) := by
  intro rem
  induction rem with
  | zero =>
    intro t U hrem hU hx hxm_lt hA hD_neg hD_pos hD_b ht_bound
    have hUsum : U.sum id ≤ b * (b - 1) / 2 := sum_subset_Ioo_le hU
    have hm_ineq : b * (b - 1) / 2 + b < m := half_sub_add_lt hm
    set y := (state a d t).1.getD 0 0
    have hy_notA : y + b ∉ (state a d t).1 := fun hmem => by
      rcases hA _ hmem with h1 | h2 <;> omega
    have hs := step_eq_step2 (state a d t).1 (state a d t).2 m (by omega) hD_neg
    set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ (state a d t).2 ∧ y + h ∉ (state a d t).1}
    obtain ⟨hpos, hle_b, hnotD, _⟩ := step2_spec (state a d t).1 (state a d t).2 y b hb hD_b hy_notA
    have heq_b : h = b := by
      by_contra hne
      have hlt_b : h < b := by omega
      have hhd : (h : ℤ) ≠ d := fun hd_eq => hnotD (by rw [hd_eq]; exact seedMem a d t)
      have hnotU : h ∉ U := fun hmU => hnotD ((hD_pos h hpos hlt_b hhd).mpr hmU)
      have hcard_le : (insert h U).card ≤ (Finset.Ioo 0 b).card := by
        apply Finset.card_le_card
        intro x hx'
        rcases Finset.mem_insert.mp hx' with rfl | hxU
        · exact Finset.mem_Ioo.mpr ⟨hpos, hlt_b⟩
        · exact hU hxU
      rw [Finset.card_insert_of_notMem hnotU, Nat.card_Ioo] at hcard_le
      omega
    exact ⟨t + 2, by omega, by omega, dSeq_step a d t (y + b) (b : ℤ) (by simpa [y, h, heq_b] using hs)⟩
  | succ rem ih =>
    intro t U hrem hU hx hxm_lt hA hD_neg hD_pos hD_b ht_bound
    have hUsum : U.sum id ≤ b * (b - 1) / 2 := sum_subset_Ioo_le hU
    have hm_ineq : b * (b - 1) / 2 + b < m := half_sub_add_lt hm
    set y := (state a d t).1.getD 0 0
    have hy_notA : y + b ∉ (state a d t).1 := fun hmem => by
      rcases hA _ hmem with h1 | h2 <;> omega
    have hs := step_eq_step2 (state a d t).1 (state a d t).2 m (by omega) hD_neg
    set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ (state a d t).2 ∧ y + h ∉ (state a d t).1}
    obtain ⟨hpos, hle_b, hnotD, _⟩ := step2_spec (state a d t).1 (state a d t).2 y b hb hD_b hy_notA
    by_cases heq_b : h = b
    · exact ⟨t + 2, by omega, by omega, dSeq_step a d t (y + b) (b : ℤ) (by simpa [y, h, heq_b] using hs)⟩
    · have hlt_b : h < b := by omega
      have hhd : (h : ℤ) ≠ d := fun hd_eq => hnotD (by rw [hd_eq]; exact seedMem a d t)
      have hnotU : h ∉ U := fun hmU => hnotD ((hD_pos h hpos hlt_b hhd).mpr hmU)
      have hst : state a d (t + 1) = ((y + h) :: (state a d t).1, (h : ℤ) :: (state a d t).2) := by
        change step (state a d t) = _; simpa [y, h] using hs
      let U' := insert h U
      have hU' : U' ⊆ Finset.Ioo 0 b := by
        intro x hx'
        rcases Finset.mem_insert.mp hx' with rfl | hxU
        · exact Finset.mem_Ioo.mpr ⟨hpos, hlt_b⟩
        · exact hU hxU
      have hcard' : U'.card = U.card + 1 := Finset.card_insert_of_notMem hnotU
      have hsum' : U'.sum id = h + U.sum id := Finset.sum_insert hnotU
      apply ih (t + 1) U' (by omega) hU'
      · rw [hst, List.getD_cons_zero, hsum']; omega
      · omega
      · rw [hst]; intro v hv; simp only [List.getD_cons_zero]
        rcases List.mem_cons.mp hv with rfl | hv
        · left; omega
        · rcases hA v hv with h1 | h2
          · left; omega
          · right; exact h2
      · rw [hst]; intro i hi1 him; exact List.mem_cons.mpr (Or.inr (hD_neg i hi1 him))
      · rw [hst]; intro p hp1 hpb hpd; rw [List.mem_cons, Finset.mem_insert]
        constructor
        · rintro (heq | hmD)
          · left; omega
          · right; exact (hD_pos p hp1 hpb hpd).mp hmD
        · rintro (rfl | hmU)
          · left; rfl
          · right; exact (hD_pos p hp1 hpb hpd).mpr hmU
      · rw [hst]; intro hmD
        rcases List.mem_cons.mp hmD with heq | hmD
        · omega
        · exact hD_b hmD
      · omega

private lemma phase_before (a : ℕ) (d : ℤ) (b m x_m : ℕ)
    (hb : 0 < b) (hxm_pos : 1 ≤ x_m) (hxm_le : x_m ≤ m + 1) (hm : b * (b + 1) / 2 + 1 ≤ m) :
    ∀ (rem t : ℕ) (U : Finset ℕ),
      rem = b - 1 - U.card →
      U ⊆ Finset.Ioo 0 b →
      (state a d t).1.getD 0 0 = x_m + U.sum id →
      (state a d t).1.getD 0 0 ≤ m + b →
      (∀ v ∈ (state a d t).1, x_m ≤ v) →
      (∀ v ∈ (state a d t).1, v ≤ (state a d t).1.getD 0 0 ∨ x_m + m ≤ v) →
      (∀ i : ℕ, 1 ≤ i → i ≤ m → -(i : ℤ) ∈ (state a d t).2) →
      (∀ i : ℕ, m < i → -(i : ℤ) ∉ (state a d t).2) →
      (∀ p : ℕ, 0 < p → p < b → (p : ℤ) ≠ d → ((p : ℤ) ∈ (state a d t).2 ↔ p ∈ U)) →
      (b : ℤ) ∉ (state a d t).2 →
      t + rem ≤ m + b - 1 →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ m + b + 2 ∧ dSeq a d j = (b : ℤ) := by
  intro rem
  induction rem with
  | zero =>
    intro t U hrem hU hx hx_upper hA_ge hA hD_neg hD_only_neg hD_pos hD_b ht_bound
    have hUsum : U.sum id ≤ b * (b - 1) / 2 := sum_subset_Ioo_le hU
    have hm_ineq : b * (b - 1) / 2 + b < m := half_sub_add_lt hm
    set x := (state a d t).1.getD 0 0
    by_cases hx_le : x ≤ m + 1
    · have hx_notA : x + b ∉ (state a d t).1 := fun hmem => by
        rcases hA _ hmem with h1 | h2 <;> omega
      have hs := step_eq_step2 (state a d t).1 (state a d t).2 m hx_le hD_neg
      set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ (state a d t).2 ∧ x + h ∉ (state a d t).1}
      obtain ⟨hpos, hle_b, hnotD, _⟩ := step2_spec (state a d t).1 (state a d t).2 x b hb hD_b hx_notA
      have heq_b : h = b := by
        by_contra hne
        have hlt_b : h < b := by omega
        have hhd : (h : ℤ) ≠ d := fun hd_eq => hnotD (by rw [hd_eq]; exact seedMem a d t)
        have hnotU : h ∉ U := fun hmU => hnotD ((hD_pos h hpos hlt_b hhd).mpr hmU)
        have hcard_le : (insert h U).card ≤ (Finset.Ioo 0 b).card := by
          apply Finset.card_le_card
          intro w hw'
          rcases Finset.mem_insert.mp hw' with rfl | hwU
          · exact Finset.mem_Ioo.mpr ⟨hpos, hlt_b⟩
          · exact hU hwU
        rw [Finset.card_insert_of_notMem hnotU, Nat.card_Ioo] at hcard_le
        omega
      exact ⟨t + 2, by omega, by omega, dSeq_step a d t (x + b) (b : ℤ) (by simpa [x, h, heq_b] using hs)⟩
    · set v := x - (m + 1)
      have hv_notA : v ∉ (state a d t).1 := fun hmA => by have := hA_ge v hmA; omega
      have hv_notD : ((v : ℤ) - (x : ℤ)) ∉ (state a d t).2 := by
        rw [show (v : ℤ) - (x : ℤ) = -((m + 1 : ℕ) : ℤ) by omega]
        exact hD_only_neg (m + 1) (by omega)
      have hg : Nat.findGreatest
          (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) = v := by
        apply Nat.findGreatest_eq_iff.mpr
        refine ⟨by omega, fun _ => ⟨by omega, hv_notD, hv_notA⟩, ?_⟩
        intro w hw_gt hw_le hP
        apply hP.2.1
        have hmem := hD_neg (x - w) (by omega) (by omega)
        rwa [show ((w : ℤ) - (x : ℤ)) = -((x - w : ℕ) : ℤ) by omega]
      have hst : state a d (t + 1) = (v :: (state a d t).1, (-((m + 1 : ℕ) : ℤ)) :: (state a d t).2) := by
        change step (state a d t) = _; unfold step; simp only
        change (if Nat.findGreatest
            (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) ≠ 0
          then _ else _) = _
        rw [hg, if_pos (by omega), show (v : ℤ) - (x : ℤ) = -((m + 1 : ℕ) : ℤ) by omega]
      apply phase_after a d b m x_m hb hxm_le hm 0 (t + 1) U hrem hU
      · rw [hst, List.getD_cons_zero]; omega
      · omega
      · rw [hst]; intro w hw; simp only [List.getD_cons_zero]
        rcases List.mem_cons.mp hw with rfl | hw
        · left; omega
        · right; exact hA_ge w hw
      · rw [hst]; intro i hi1 him; exact List.mem_cons.mpr (Or.inr (hD_neg i hi1 him))
      · rw [hst]; intro p hp1 hpb hpd; rw [List.mem_cons]
        constructor
        · rintro (heq | hmD)
          · omega
          · exact (hD_pos p hp1 hpb hpd).mp hmD
        · intro hmU; right; exact (hD_pos p hp1 hpb hpd).mpr hmU
      · rw [hst]; intro hmD
        rcases List.mem_cons.mp hmD with heq | hmD
        · omega
        · exact hD_b hmD
      · omega
  | succ rem ih =>
    intro t U hrem hU hx hx_upper hA_ge hA hD_neg hD_only_neg hD_pos hD_b ht_bound
    have hUsum : U.sum id ≤ b * (b - 1) / 2 := sum_subset_Ioo_le hU
    have hm_ineq : b * (b - 1) / 2 + b < m := half_sub_add_lt hm
    set x := (state a d t).1.getD 0 0
    by_cases hx_le : x ≤ m + 1
    · have hx_notA : x + b ∉ (state a d t).1 := fun hmem => by
        rcases hA _ hmem with h1 | h2 <;> omega
      have hs := step_eq_step2 (state a d t).1 (state a d t).2 m hx_le hD_neg
      set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ (state a d t).2 ∧ x + h ∉ (state a d t).1}
      obtain ⟨hpos, hle_b, hnotD, _⟩ := step2_spec (state a d t).1 (state a d t).2 x b hb hD_b hx_notA
      by_cases heq_b : h = b
      · exact ⟨t + 2, by omega, by omega, dSeq_step a d t (x + b) (b : ℤ) (by simpa [x, h, heq_b] using hs)⟩
      · have hlt_b : h < b := by omega
        have hhd : (h : ℤ) ≠ d := fun hd_eq => hnotD (by rw [hd_eq]; exact seedMem a d t)
        have hnotU : h ∉ U := fun hmU => hnotD ((hD_pos h hpos hlt_b hhd).mpr hmU)
        have hst : state a d (t + 1) = ((x + h) :: (state a d t).1, (h : ℤ) :: (state a d t).2) := by
          change step (state a d t) = _; simpa [x, h] using hs
        let U' := insert h U
        have hU' : U' ⊆ Finset.Ioo 0 b := by
          intro w hw'
          rcases Finset.mem_insert.mp hw' with rfl | hwU
          · exact Finset.mem_Ioo.mpr ⟨hpos, hlt_b⟩
          · exact hU hwU
        have hcard' : U'.card = U.card + 1 := Finset.card_insert_of_notMem hnotU
        have hsum' : U'.sum id = h + U.sum id := Finset.sum_insert hnotU
        apply ih (t + 1) U' (by omega) hU'
        · rw [hst, List.getD_cons_zero, hsum']; omega
        · rw [hst, List.getD_cons_zero]; omega
        · rw [hst]; intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · have hlen : 0 < (state a d t).1.length := by rw [(inv a d t).2.2.1]; omega
            have := hA_ge x (by rw [show x = (state a d t).1[0]'hlen from List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen)
            omega
          · exact hA_ge w hw
        · rw [hst]; intro w hw; simp only [List.getD_cons_zero]
          rcases List.mem_cons.mp hw with rfl | hw
          · left; omega
          · rcases hA w hw with h1 | h2
            · left; omega
            · right; exact h2
        · rw [hst]; intro i hi1 him; exact List.mem_cons.mpr (Or.inr (hD_neg i hi1 him))
        · rw [hst]; intro i him hmD
          rcases List.mem_cons.mp hmD with heq | hmD
          · omega
          · exact hD_only_neg i him hmD
        · rw [hst]; intro p hp1 hpb hpd; rw [List.mem_cons, Finset.mem_insert]
          constructor
          · rintro (heq | hmD)
            · left; omega
            · right; exact (hD_pos p hp1 hpb hpd).mp hmD
          · rintro (rfl | hmU)
            · left; rfl
            · right; exact (hD_pos p hp1 hpb hpd).mpr hmU
        · rw [hst]; intro hmD
          rcases List.mem_cons.mp hmD with heq | hmD
          · omega
          · exact hD_b hmD
        · omega
    · set v := x - (m + 1)
      have hv_notA : v ∉ (state a d t).1 := fun hmA => by have := hA_ge v hmA; omega
      have hv_notD : ((v : ℤ) - (x : ℤ)) ∉ (state a d t).2 := by
        rw [show (v : ℤ) - (x : ℤ) = -((m + 1 : ℕ) : ℤ) by omega]
        exact hD_only_neg (m + 1) (by omega)
      have hg : Nat.findGreatest
          (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) = v := by
        apply Nat.findGreatest_eq_iff.mpr
        refine ⟨by omega, fun _ => ⟨by omega, hv_notD, hv_notA⟩, ?_⟩
        intro w hw_gt hw_le hP
        apply hP.2.1
        have hmem := hD_neg (x - w) (by omega) (by omega)
        rwa [show ((w : ℤ) - (x : ℤ)) = -((x - w : ℕ) : ℤ) by omega]
      have hst : state a d (t + 1) = (v :: (state a d t).1, (-((m + 1 : ℕ) : ℤ)) :: (state a d t).2) := by
        change step (state a d t) = _; unfold step; simp only
        change (if Nat.findGreatest
            (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) ≠ 0
          then _ else _) = _
        rw [hg, if_pos (by omega), show (v : ℤ) - (x : ℤ) = -((m + 1 : ℕ) : ℤ) by omega]
      apply phase_after a d b m x_m hb hxm_le hm (rem + 1) (t + 1) U hrem hU
      · rw [hst, List.getD_cons_zero]; omega
      · omega
      · rw [hst]; intro w hw; simp only [List.getD_cons_zero]
        rcases List.mem_cons.mp hw with rfl | hw
        · left; omega
        · right; exact hA_ge w hw
      · rw [hst]; intro i hi1 him; exact List.mem_cons.mpr (Or.inr (hD_neg i hi1 him))
      · rw [hst]; intro p hp1 hpb hpd; rw [List.mem_cons]
        constructor
        · rintro (heq | hmD)
          · omega
          · exact (hD_pos p hp1 hpb hpd).mp hmD
        · intro hmU; right; exact (hD_pos p hp1 hpb hpd).mpr hmU
      · rw [hst]; intro hmD
        rcases List.mem_cons.mp hmD with heq | hmD
        · omega
        · exact hD_b hmD
      · omega

private lemma analytic_large_m (a : ℕ) (d : ℤ) (b m : ℕ)
    (hd : 0 ≤ d) (hb : 1 ≤ b) (hm_lt : tri m < a) (hm_le : a ≤ tri (m + 1))
    (hbm : b * (b + 1) / 2 + 1 ≤ m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max 107 (Nat.sqrt (2 * a) + b + 2) ∧ dSeq a d j = (b : ℤ) := by
  by_cases hdb : d = (b : ℤ)
  · obtain ⟨j, hj1, hj_le, hj_eq⟩ := pointIndex a d d 0 (seedMem a d 0)
    exact ⟨j, hj1, by omega, by rw [hj_eq, hdb]⟩
  have hm_sqrt : m ≤ Nat.sqrt (2 * a) := le_sqrt_two_mul hm_lt
  obtain ⟨hhead, hA_ge, hA_gap, hD, _⟩ := phase1 a d hd m hm_lt m le_rfl
  set x_m := a - tri m
  have hxm_le : x_m ≤ m + 1 := by have := tri_succ m; omega
  have htri_prev : a - tri (m - 1) = x_m + m := by
    have h1 := tri_succ (m - 1)
    rw [show m - 1 + 1 = m by omega] at h1; omega
  obtain ⟨j, hj1, hj_le, hj_eq⟩ := phase_before a d b m x_m (by omega) (by omega) hxm_le hbm (b - 1) m ∅
    (by simp) (by simp) (by simpa [x_m] using hhead) (by omega)
    (by simpa [x_m] using hA_ge)
    (by intro v hv; rcases hA_gap v hv with h1 | h2; left; omega; right; rw [← htri_prev]; exact h2)
    (by intro i hi1 him; rw [hD]; right; exact ⟨i, hi1, him, rfl⟩)
    (by intro i him hmD; rw [hD] at hmD; rcases hmD with heq | ⟨j, _, hjm, heq⟩ <;> omega)
    (by intro p hp1 _ hpd; rw [hD]; simp only [Finset.notMem_empty, iff_false]
        rintro (heq | ⟨j, hj1, _, heq⟩) <;> omega)
    (by rw [hD]; rintro (heq | ⟨j, hj1, _, heq⟩) <;> omega)
    (by omega)
  exact ⟨j, hj1, by omega, hj_eq⟩

/-! ### Part 2: Raw `Nat` Bitmask Engine & Soundness -/

private def bitOf (mask i : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1

private lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
private lemma nat_xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl

private lemma bitOf_eq_testBit (mask i : ℕ) : bitOf mask i = mask.testBit i := by
  unfold bitOf Nat.testBit
  rw [nat_land_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  by_cases h : (mask / 2 ^ i) % 2 = 1
  · rw [h]; rfl
  · have h0 : (mask / 2 ^ i) % 2 = 0 := by omega
    rw [h0]; rfl

private lemma bitOf_zero (i : ℕ) : bitOf 0 i = false := by
  rw [bitOf_eq_testBit]; simp

private lemma bitOf_lor (a b i : ℕ) :
    bitOf (Nat.lor a b) i = (bitOf a i || bitOf b i) := by
  simp only [bitOf_eq_testBit, nat_lor_eq]; exact Nat.testBit_lor a b i

private lemma bitOf_shiftLeft_one (j i : ℕ) :
    bitOf (Nat.shiftLeft 1 j) i = (i == j) := by
  simp only [bitOf_eq_testBit, nat_shl_eq]
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma testBit_8190_of_le {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 12) :
    Nat.testBit 8190 i = true := by
  interval_cases i <;> decide

private lemma bitOf_clear (need j i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 12) :
    bitOf (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 j))) i =
      (bitOf need i && (i != j)) := by
  simp only [bitOf_eq_testBit, nat_land_eq, nat_xor_eq, nat_shl_eq]
  rw [Nat.testBit_land, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  have h8 : Nat.testBit 8190 i = true := testBit_8190_of_le hi1 hi2
  by_cases hji : j = i
  · subst hji; simp [h8]
  · simp [hji, h8, Ne.symm hji]

private lemma bitOf_8190 {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 12) :
    bitOf 8190 i = true := by
  rw [bitOf_eq_testBit]; exact testBit_8190_of_le hi1 hi2

private lemma state_snd_mono {a : ℕ} {d z : ℤ} {t : ℕ} (s : ℕ)
    (hz : z ∈ (state a d t).2) : z ∈ (state a d (t + s)).2 := by
  induction s with
  | zero => simpa using hz
  | succ s ih =>
    obtain ⟨v, e, he, -⟩ := step_spec (state a d (t + s)).1 (state a d (t + s)).2
    change z ∈ (step (state a d (t + s))).2
    rw [he]
    exact List.mem_cons.mpr (.inr ih)

private def firstZero (avail h : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    if Nat.beq (Nat.land avail 1) 0 then h
    else firstZero (Nat.shiftRight avail 1) (Nat.add h 1) fuel

private lemma firstZero_spec (avail h fuel : ℕ) (hne : firstZero avail h fuel ≠ 0) :
    let r := firstZero avail h fuel
    h ≤ r ∧ r < h + fuel ∧ bitOf avail (r - h) = false ∧ ∀ u : ℕ, u < r - h → bitOf avail u = true := by
  induction fuel generalizing avail h with
  | zero => simp [firstZero] at hne
  | succ fuel ih =>
    simp only [firstZero, nat_add_eq, nat_shr_eq, nat_land_eq] at hne ⊢
    by_cases hb : Nat.beq (avail &&& 1) 0 = true
    · rw [if_pos hb]
      have h0 : bitOf avail 0 = false := by
        unfold bitOf; rw [nat_land_eq, nat_shr_eq]; simp only [Nat.shiftRight_zero]
        have hz : avail &&& 1 = 0 := by simpa [Nat.beq_eq] using hb
        rw [hz]; rfl
      exact ⟨le_rfl, by omega, by simpa using h0, fun u hu => by omega⟩
    · rw [if_neg hb] at hne ⊢
      have h0 : bitOf avail 0 = true := by
        unfold bitOf; rw [nat_land_eq, nat_shr_eq]; simp only [Nat.shiftRight_zero]
        have hnz : avail &&& 1 ≠ 0 := fun h => hb (by simp [h])
        have hle : avail &&& 1 ≤ 1 := Nat.and_le_right
        have h1 : avail &&& 1 = 1 := by omega
        rw [h1]; rfl
      obtain ⟨h1, hlt, h2, h3⟩ := ih (avail >>> 1) (h + 1) hne
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have heq : firstZero (avail >>> 1) (h + 1) fuel - h =
            (firstZero (avail >>> 1) (h + 1) fuel - (h + 1)) + 1 := by omega
        rw [heq, bitOf_eq_testBit]
        rw [bitOf_eq_testBit] at h2
        rwa [Nat.testBit_shiftRight, show 1 + (firstZero (avail >>> 1) (h + 1) fuel - (h + 1)) =
          firstZero (avail >>> 1) (h + 1) fuel - (h + 1) + 1 by omega] at h2
      · intro u hu
        cases u with
        | zero => exact h0
        | succ u =>
          have := h3 u (by omega)
          rw [bitOf_eq_testBit] at this ⊢
          rwa [Nat.testBit_shiftRight, Nat.add_comm 1 u] at this

private def findDescGo (negD V y m k yk : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    if Nat.beq (Nat.land (Nat.shiftRight negD k) 1) 0 then
      if Nat.beq (Nat.land (Nat.shiftRight V yk) 1) 0 then k
      else findDescGo negD V y m (Nat.add k 1) (Nat.sub yk 1) fuel
    else findDescGo negD V y m (Nat.add k 1) (Nat.sub yk 1) fuel

private def findDescFast (negD V y m : ℕ) : ℕ :=
  let y1 := Nat.sub y (Nat.add m 1)
  if Nat.beq (Nat.land (Nat.shiftRight negD 1) 1) 0 then
    if Nat.beq (Nat.land (Nat.shiftRight V y1) 1) 0 then 1
    else
      let y2 := Nat.sub y1 1
      if Nat.beq (Nat.land (Nat.shiftRight negD 2) 1) 0 then
        if Nat.beq (Nat.land (Nat.shiftRight V y2) 1) 0 then 2
        else findDescGo negD V y m 3 (Nat.sub y2 1) 35
      else findDescGo negD V y m 3 (Nat.sub y2 1) 35
  else
    let y2 := Nat.sub y1 1
    if Nat.beq (Nat.land (Nat.shiftRight negD 2) 1) 0 then
      if Nat.beq (Nat.land (Nat.shiftRight V y2) 1) 0 then 2
      else findDescGo negD V y m 3 (Nat.sub y2 1) 35
    else findDescGo negD V y m 3 (Nat.sub y2 1) 35

private lemma findDescGo_spec (negD V y m k yk fuel : ℕ)
    (hyk : yk = y - (m + k)) (hk_pos : 1 ≤ k)
    (hne : findDescGo negD V y m k yk fuel ≠ 0) :
    let r := findDescGo negD V y m k yk fuel
    k ≤ r ∧ r < k + fuel ∧ bitOf negD r = false ∧ bitOf V (y - (m + r)) = false ∧
      ∀ j : ℕ, k ≤ j → j < r → bitOf negD j = true ∨ bitOf V (y - (m + j)) = true := by
  induction fuel generalizing k yk with
  | zero => simp [findDescGo] at hne
  | succ fuel ih =>
    simp only [findDescGo, nat_add_eq, nat_sub_eq, nat_shr_eq, nat_land_eq] at hne ⊢
    by_cases hD : bitOf negD k = false
    · have hD' : Nat.beq (negD >>> k &&& 1) 0 = true := by
        unfold bitOf at hD; rw [nat_land_eq, nat_shr_eq] at hD
        have hle : negD >>> k &&& 1 ≤ 1 := Nat.and_le_right
        have hne1 : negD >>> k &&& 1 ≠ 1 := fun h => by rw [h] at hD; cases hD
        have h0 : negD >>> k &&& 1 = 0 := by omega
        rw [h0]; rfl
      rw [if_pos hD'] at hne ⊢
      by_cases hV : bitOf V yk = false
      · have hV' : Nat.beq (V >>> yk &&& 1) 0 = true := by
          unfold bitOf at hV; rw [nat_land_eq, nat_shr_eq] at hV
          have hle : V >>> yk &&& 1 ≤ 1 := Nat.and_le_right
          have hne1 : V >>> yk &&& 1 ≠ 1 := fun h => by rw [h] at hV; cases hV
          have h0 : V >>> yk &&& 1 = 0 := by omega
          rw [h0]; rfl
        rw [if_pos hV']
        exact ⟨le_rfl, by omega, hD, hyk ▸ hV, fun j hj1 hj2 => by omega⟩
      · have hV' : Nat.beq (V >>> yk &&& 1) 0 = false := by
          unfold bitOf at hV; rw [nat_land_eq, nat_shr_eq] at hV
          have hle : V >>> yk &&& 1 ≤ 1 := Nat.and_le_right
          have hne0 : V >>> yk &&& 1 ≠ 0 := fun h => by rw [h] at hV; exact hV rfl
          have h1 : V >>> yk &&& 1 = 1 := by omega
          rw [h1]; rfl
        rw [if_neg (by rw [hV']; decide)] at hne ⊢
        obtain ⟨h1, hlt, h2, h3, h4⟩ := ih (k + 1) (yk - 1) (by omega) (by omega) hne
        refine ⟨by omega, by omega, h2, h3, fun j hj1 hj2 => ?_⟩
        by_cases hjk : j = k
        · subst hjk; right; rw [← hyk]; cases hVe : bitOf V yk <;> simp_all
        · exact h4 j (by omega) hj2
    · have hD' : Nat.beq (negD >>> k &&& 1) 0 = false := by
        unfold bitOf at hD; rw [nat_land_eq, nat_shr_eq] at hD
        have hle : negD >>> k &&& 1 ≤ 1 := Nat.and_le_right
        have hne0 : negD >>> k &&& 1 ≠ 0 := fun h => by rw [h] at hD; exact hD rfl
        have h1 : negD >>> k &&& 1 = 1 := by omega
        rw [h1]; rfl
      rw [if_neg (by rw [hD']; decide)] at hne ⊢
      obtain ⟨h1, hlt, h2, h3, h4⟩ := ih (k + 1) (yk - 1) (by omega) (by omega) hne
      refine ⟨by omega, by omega, h2, h3, fun j hj1 hj2 => ?_⟩
      by_cases hjk : j = k
      · subst hjk; left; cases hDe : bitOf negD j <;> simp_all
      · exact h4 j (by omega) hj2

private lemma findDescFast_eq_go (negD V y m : ℕ) :
    findDescFast negD V y m = findDescGo negD V y m 1 (y - (m + 1)) 37 := by
  unfold findDescFast
  conv_rhs => unfold findDescGo
  simp only [nat_add_eq, nat_sub_eq]
  by_cases h1d : Nat.beq (Nat.land (Nat.shiftRight negD 1) 1) 0 = true
  · rw [if_pos h1d, if_pos h1d]
    by_cases h1v : Nat.beq (Nat.land (Nat.shiftRight V (y - (m + 1))) 1) 0 = true
    · rw [if_pos h1v, if_pos h1v]
    · rw [if_neg h1v, if_neg h1v]
      conv_rhs => unfold findDescGo
      rfl
  · rw [if_neg h1d, if_neg h1d]
    conv_rhs => unfold findDescGo
    rfl

private lemma findDescFast_spec (negD V y m : ℕ) (hne : findDescFast negD V y m ≠ 0) :
    let r := findDescFast negD V y m
    1 ≤ r ∧ r ≤ 37 ∧ bitOf negD r = false ∧ bitOf V (y - (m + r)) = false ∧
      ∀ j : ℕ, 1 ≤ j → j < r → bitOf negD j = true ∨ bitOf V (y - (m + j)) = true := by
  rw [findDescFast_eq_go] at hne ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := findDescGo_spec negD V y m 1 (y - (m + 1)) 37 rfl le_rfl hne
  exact ⟨h1, by omega, h3, h4, h5⟩

private def phase1MaskGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, acc, mask =>
    if Nat.blt acc 128 then Nat.lor mask (Nat.shiftLeft 1 (Nat.add 128 acc)) else mask
  | k + 1, acc, mask =>
    if Nat.blt acc 128 then
      phase1MaskGo m k (Nat.add acc (k + 1)) (Nat.lor mask (Nat.shiftLeft 1 (Nat.add 128 acc)))
    else mask

private lemma phase1MaskGo_spec (m k acc mask i : ℕ)
    (hacc : acc = tri m - tri k) (hk : k ≤ m) (hi : i < 256) :
    bitOf (phase1MaskGo m k acc mask) i = true ↔
      bitOf mask i = true ∨ ∃ j : ℕ, j ≤ k ∧ 128 + (tri m - tri j) = i := by
  induction k generalizing acc mask with
  | zero =>
    simp only [phase1MaskGo, nat_add_eq]
    by_cases hlt : acc < 128
    · rw [if_pos (by simpa [Nat.blt_eq] using hlt)]
      rw [bitOf_lor, bitOf_shiftLeft_one]
      simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (hm | rfl)
        · left; exact hm
        · right; exact ⟨0, le_rfl, by rw [hacc]⟩
      · rintro (hm | ⟨j, hj, hji⟩)
        · left; exact hm
        · right; simp only [Nat.le_zero.mp hj] at hji; rw [hacc]; exact hji.symm
    · rw [if_neg (by simpa [Nat.blt_eq] using hlt)]
      constructor
      · intro hm; left; exact hm
      · rintro (hm | ⟨j, hj, hji⟩)
        · exact hm
        · simp only [Nat.le_zero.mp hj] at hji; omega
  | succ k ih =>
    simp only [phase1MaskGo, nat_add_eq]
    by_cases hlt : acc < 128
    · rw [if_pos (by simpa [Nat.blt_eq] using hlt)]
      have hacc' : acc + (k + 1) = tri m - tri k := by
        have hs := tri_succ k
        have htm := tri_mono hk
        omega
      rw [ih (acc + (k + 1)) (Nat.lor mask (Nat.shiftLeft 1 (128 + acc))) hacc' (by omega)]
      rw [bitOf_lor, bitOf_shiftLeft_one]
      simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ((hm | rfl) | ⟨j, hj, hji⟩)
        · left; exact hm
        · right; exact ⟨k + 1, le_rfl, by rw [hacc]⟩
        · right; exact ⟨j, by omega, hji⟩
      · rintro (hm | ⟨j, hj, hji⟩)
        · left; left; exact hm
        · by_cases hjk : j = k + 1
          · left; right; subst hjk; rw [hacc]; exact hji.symm
          · right; exact ⟨j, by omega, hji⟩
    · rw [if_neg (by simpa [Nat.blt_eq] using hlt)]
      constructor
      · intro hm; left; exact hm
      · rintro (hm | ⟨j, hj, hji⟩)
        · exact hm
        · have htm := tri_mono hj; have htm2 := tri_mono hk; omega

private def phase1Mask (m : ℕ) : ℕ :=
  phase1MaskGo m m 0 0

private lemma phase1Mask_spec (m i : ℕ) (hi : i < 256) :
    bitOf (phase1Mask m) i = true ↔ ∃ j : ℕ, j ≤ m ∧ 128 + (tri m - tri j) = i := by
  unfold phase1Mask
  rw [phase1MaskGo_spec m m 0 0 i (by omega) le_rfl hi]
  simp [bitOf_zero]

private structure RelInv (a : ℕ) (d : ℤ) (m x_m t y V posD negD : ℕ) : Prop where
  hxm_pos : 1 ≤ x_m
  hxm_le : x_m ≤ m + 1
  hm_le : m ≤ 78
  hy_le : y ≤ 225
  hhead : (state a d t).1.getD 0 0 + 128 = x_m + y
  hV : ∀ i : ℕ, i < 256 → (bitOf V i = true ↔ ∃ v ∈ (state a d t).1, v + 128 = x_m + i)
  hD_neg_base : ∀ i : ℕ, 1 ≤ i → i ≤ m → -(i : ℤ) ∈ (state a d t).2
  hD_neg : ∀ k : ℕ, 1 ≤ k → (-((m + k : ℕ) : ℤ) ∈ (state a d t).2 ↔ bitOf negD k = true)
  hD_pos : ∀ h : ℕ, 1 ≤ h → ((h : ℤ) ∈ (state a d t).2 ↔ bitOf posD h = true)

private lemma phase1_RelInv (a : ℕ) (d : ℤ) (hd : 0 ≤ d) (m x_m : ℕ)
    (hm_lt : tri m < a) (hxm : x_m = a - tri m) (hxm_le : x_m ≤ m + 1) (hm_le : m ≤ 78) :
    let dN := d.toNat
    let pos0 := if Nat.beq dN 0 then 0 else Nat.shiftLeft 1 dN
    RelInv a d m x_m m 128 (phase1Mask m) pos0 0 := by
  intro dN pos0
  obtain ⟨hhead, _, _, hD, hAmem⟩ := phase1 a d hd m hm_lt m le_rfl
  refine ⟨by omega, hxm_le, hm_le, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [phase1Mask_spec m i hi]
    constructor
    · rintro ⟨j, hj, hji⟩
      have hmem_all : ∀ t ≤ m, ∀ j ≤ t, a - tri j ∈ (state a d t).1 := by
        intro t ht
        induction t with
        | zero => intro j hj; simp [Nat.le_zero.mp hj, state, tri]
        | succ t iht =>
          intro j hj
          have hlen : 0 < (state a d (t + 1)).1.length := by rw [(inv a d (t + 1)).2.2.1]; omega
          by_cases hjt : j = t + 1
          · subst hjt
            have hh := (phase1 a d hd m hm_lt (t + 1) ht).1
            rw [show a - tri (t + 1) = (state a d (t + 1)).1[0]'hlen from by
              rw [← List.getD_eq_getElem _ _ hlen, hh]]
            exact List.getElem_mem hlen
          · obtain ⟨v, e, hs, -⟩ := step_spec (state a d t).1 (state a d t).2
            have hst : state a d (t + 1) = (v :: (state a d t).1, e :: (state a d t).2) := hs
            rw [hst]; exact List.mem_cons.mpr (Or.inr (iht (by omega) j (by omega)))
      have htm := tri_mono hj
      exact ⟨a - tri j, hmem_all m le_rfl j hj, by omega⟩
    · rintro ⟨v, hv, hvi⟩
      obtain ⟨j, hj, hvj⟩ := hAmem v hv
      have htm := tri_mono hj
      exact ⟨j, hj, by omega⟩
  · intro i hi1 him; rw [hD]; right; exact ⟨i, hi1, him, rfl⟩
  · intro k hk
    rw [hD, bitOf_zero]
    simp only [Bool.false_eq_true, iff_false]
    rintro (heq | ⟨i, _, him, heq⟩) <;> omega
  · intro h hh
    rw [hD]
    have hnoneg : ¬∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ (h : ℤ) = -(i : ℤ) := by rintro ⟨i, _, _, heq⟩; omega
    simp only [hnoneg, or_false]
    by_cases hd0 : dN = 0
    · have : pos0 = 0 := by simp [pos0, hd0]
      rw [this, bitOf_zero]
      simp only [Bool.false_eq_true, iff_false]
      omega
    · have : pos0 = Nat.shiftLeft 1 dN := by simp [pos0, hd0]
      rw [this, bitOf_shiftLeft_one]
      simp only [beq_iff_eq]
      omega

private lemma step_rel_desc {a : ℕ} {d : ℤ} {m x_m t y V posD negD k : ℕ}
    (hinv : RelInv a d m x_m t y V posD negD)
    (hk_eq : k = findDescFast negD V y m) (hk_ne : k ≠ 0)
    (hcond : m + k + 129 ≤ x_m + y) :
    let w := m + k
    let y' := y - w
    RelInv a d m x_m (t + 1) y' (Nat.lor V (Nat.shiftLeft 1 y')) posD (Nat.lor negD (Nat.shiftLeft 1 k)) := by
  intro w y'
  obtain ⟨hk_pos, hk_le37, hk_notD, hk_notV, hk_min⟩ := findDescFast_spec negD V y m (hk_eq ▸ hk_ne)
  rw [← hk_eq] at hk_pos hk_le37 hk_notD hk_notV hk_min
  have hy_ge : w ≤ y := by have := hinv.hxm_le; have := hinv.hm_le; omega
  have hy'_lt : y' < 256 := by have := hinv.hy_le; omega
  set A := (state a d t).1
  set D := (state a d t).2
  set x := A.getD 0 0
  have hx_eq : x + 128 = x_m + y := hinv.hhead
  set v := x - w
  have hv_pos : 1 ≤ v := by omega
  have hv_le : v ≤ x - 1 := by omega
  have hv_notD : ((v : ℤ) - (x : ℤ)) ∉ D := by
    rw [show (v : ℤ) - (x : ℤ) = -((m + k : ℕ) : ℤ) by omega, hinv.hD_neg k hk_pos]
    simp [hk_notD]
  have hv_notA : v ∉ A := by
    intro hmem
    have : bitOf V y' = true := (hinv.hV y' hy'_lt).mpr ⟨v, hmem, by omega⟩
    rw [hk_notV] at this; cases this
  have hg : Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) = v := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨hv_le, fun _ => ⟨hv_pos, hv_notD, hv_notA⟩, ?_⟩
    intro u hu_gt hu_le hP
    have hdiff_pos : 1 ≤ x - u := by omega
    have hdiff_lt : x - u < w := by omega
    by_cases hle_m : x - u ≤ m
    · apply hP.2.1
      rw [show (u : ℤ) - (x : ℤ) = -((x - u : ℕ) : ℤ) by omega]
      exact hinv.hD_neg_base (x - u) hdiff_pos hle_m
    · set j := x - u - m
      have hj1 : 1 ≤ j := by omega
      have hjk : j < k := by omega
      rcases hk_min j hj1 hjk with hd' | hv'
      · apply hP.2.1
        rw [show (u : ℤ) - (x : ℤ) = -((m + j : ℕ) : ℤ) by omega, hinv.hD_neg j hj1]
        exact hd'
      · apply hP.2.2
        have hlt256 : y - (m + j) < 256 := by have := hinv.hy_le; omega
        have hy_ge_j : m + j ≤ y := by
          have := hinv.hxm_le; have := hinv.hm_le
          have hj_lt : m + j < x := by omega
          omega
        obtain ⟨u', hu'mem, hu'eq⟩ := (hinv.hV (y - (m + j)) hlt256).mp hv'
        have : u' = u := by omega
        rwa [← this]
  have hst : state a d (t + 1) = (v :: A, (-((m + k : ℕ) : ℤ)) :: D) := by
    change step (A, D) = _; unfold step; simp only
    change (if Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) ≠ 0
      then _ else _) = _
    rw [hg, if_pos (by omega), show (v : ℤ) - (x : ℤ) = -((m + k : ℕ) : ℤ) by omega]
  refine ⟨hinv.hxm_pos, hinv.hxm_le, hinv.hm_le, by have := hinv.hy_le; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst, List.getD_cons_zero]; omega
  · intro i hi
    rw [hst, bitOf_lor, bitOf_shiftLeft_one]
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (hVi | rfl)
      · obtain ⟨u, hu, hui⟩ := (hinv.hV i hi).mp hVi
        exact ⟨u, List.mem_cons.mpr (.inr hu), hui⟩
      · exact ⟨v, List.mem_cons.mpr (.inl rfl), by omega⟩
    · rintro ⟨u, hu, hui⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · right; omega
      · left; exact (hinv.hV i hi).mpr ⟨u, hu, hui⟩
  · intro i hi1 him; rw [hst]; exact List.mem_cons.mpr (.inr (hinv.hD_neg_base i hi1 him))
  · intro j hj
    rw [hst, List.mem_cons, bitOf_lor, bitOf_shiftLeft_one, hinv.hD_neg j hj]
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (heq | hbit); right; omega; left; exact hbit
    · rintro (hbit | rfl); right; exact hbit; left; rfl
  · intro h hh
    rw [hst, List.mem_cons, hinv.hD_pos h hh]
    constructor
    · rintro (heq | hor); omega; exact hor
    · intro hor; right; exact hor

private lemma step_rel_rise {a : ℕ} {d : ℤ} {m x_m t y V posD negD k h : ℕ}
    (hinv : RelInv a d m x_m t y V posD negD)
    (hk_eq : k = findDescFast negD V y m) (hk_ne : k ≠ 0)
    (hcond : x_m + y < m + k + 129)
    (hh_eq : h = firstZero (Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (y + 1))) 1 24)
    (hh_ne : h ≠ 0)
    (hh_bound : y + h ≤ 225) :
    let y' := y + h
    RelInv a d m x_m (t + 1) y' (Nat.lor V (Nat.shiftLeft 1 y')) (Nat.lor posD (Nat.shiftLeft 1 h)) negD ∧
    (h : ℤ) ∈ (state a d (t + 1)).2 := by
  intro y'
  obtain ⟨hk_pos, hk_le37, _, _, hk_min⟩ := findDescFast_spec negD V y m (hk_eq ▸ hk_ne)
  rw [← hk_eq] at hk_pos hk_le37 hk_min
  set avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (y + 1))
  obtain ⟨hh_pos, _, hh_free, hh_min⟩ := firstZero_spec avail 1 24 (hh_eq ▸ hh_ne)
  rw [← hh_eq] at hh_pos hh_free hh_min
  have hy'_lt : y' < 256 := by omega
  set A := (state a d t).1
  set D := (state a d t).2
  set x := A.getD 0 0
  have hx_eq : x + 128 = x_m + y := hinv.hhead
  -- Prove no descent is available
  have hg : Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) = 0 := by
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro u hu1 hu2 hP
    have hdiff_pos : 1 ≤ x - u := by omega
    have hdiff_lt : x - u < m + k := by omega
    by_cases hle_m : x - u ≤ m
    · apply hP.2.1
      rw [show (u : ℤ) - (x : ℤ) = -((x - u : ℕ) : ℤ) by omega]
      exact hinv.hD_neg_base (x - u) hdiff_pos hle_m
    · set j := x - u - m
      have hj1 : 1 ≤ j := by omega
      have hjk : j < k := by omega
      rcases hk_min j hj1 hjk with hd' | hv'
      · apply hP.2.1
        rw [show (u : ℤ) - (x : ℤ) = -((m + j : ℕ) : ℤ) by omega, hinv.hD_neg j hj1]
        exact hd'
      · apply hP.2.2
        have hlt256 : y - (m + j) < 256 := by have := hinv.hy_le; omega
        have hy_ge_j : m + j ≤ y := by
          have := hinv.hxm_le; have := hinv.hm_le
          have hj_lt : m + j < x := by omega
          omega
        obtain ⟨u', hu'mem, hu'eq⟩ := (hinv.hV (y - (m + j)) hlt256).mp hv'
        have : u' = u := by omega
        rwa [← this]
  -- Prove sInf = h
  have havail_bit : ∀ u : ℕ, bitOf avail u = (bitOf posD (u + 1) || bitOf V (y + (u + 1))) := by
    intro u
    rw [bitOf_lor, bitOf_eq_testBit, bitOf_eq_testBit, nat_shr_eq, nat_shr_eq,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight, ← bitOf_eq_testBit, ← bitOf_eq_testBit]
    rw [show 1 + u = u + 1 by omega, show Nat.add y 1 + u = y + (u + 1) by rw [nat_add_eq]; omega]
  have hh_notD : (h : ℤ) ∉ D := by
    have hfr := hh_free; rw [havail_bit (h - 1), show h - 1 + 1 = h by omega] at hfr
    simp only [Bool.or_eq_false_iff] at hfr
    rw [hinv.hD_pos h hh_pos, hfr.1]; decide
  have hh_notA : x + h ∉ A := by
    have hfr := hh_free; rw [havail_bit (h - 1), show h - 1 + 1 = h by omega] at hfr
    simp only [Bool.or_eq_false_iff] at hfr
    intro hmem
    have hbv : bitOf V y' = true := (hinv.hV y' hy'_lt).mpr ⟨x + h, hmem, by omega⟩
    rw [hfr.2] at hbv; cases hbv
  have hsInf : sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} = h := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨hh_pos, hh_notD, hh_notA⟩
    · have hmem := Nat.sInf_mem (firstRising A D x)
      by_contra hlt; push Not at hlt
      have hmn := hh_min (sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} - 1) (by have := hmem.1; omega)
      rw [havail_bit, show sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} - 1 + 1 =
        sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} by have := hmem.1; omega] at hmn
      simp only [Bool.or_eq_true] at hmn
      rcases hmn with hp | hv
      · exact hmem.2.1 ((hinv.hD_pos _ hmem.1).mpr hp)
      · obtain ⟨u', hu'mem, hu'eq⟩ := (hinv.hV _ (by omega)).mp hv
        have heq_u : u' = x + sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} := by omega
        exact hmem.2.2 (heq_u ▸ hu'mem)
  have hst : state a d (t + 1) = ((x + h) :: A, (h : ℤ) :: D) := by
    change step (A, D) = _; unfold step; simp only
    change (if Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) ≠ 0
      then _ else _) = _
    rw [hg, if_neg (by omega), hsInf]
  refine ⟨⟨hinv.hxm_pos, hinv.hxm_le, hinv.hm_le, hh_bound, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hst, List.getD_cons_zero]; omega
  · intro i hi
    rw [hst, bitOf_lor, bitOf_shiftLeft_one]
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (hVi | rfl)
      · obtain ⟨u, hu, hui⟩ := (hinv.hV i hi).mp hVi
        exact ⟨u, List.mem_cons.mpr (.inr hu), hui⟩
      · exact ⟨x + h, List.mem_cons.mpr (.inl rfl), by omega⟩
    · rintro ⟨u, hu, hui⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · right; omega
      · left; exact (hinv.hV i hi).mpr ⟨u, hu, hui⟩
  · intro i hi1 him; rw [hst]; exact List.mem_cons.mpr (.inr (hinv.hD_neg_base i hi1 him))
  · intro j hj
    rw [hst, List.mem_cons, hinv.hD_neg j hj]
    constructor
    · rintro (heq | hbit); omega; exact hbit
    · intro hbit; right; exact hbit
  · intro p hp
    rw [hst, List.mem_cons, bitOf_lor, bitOf_shiftLeft_one, hinv.hD_pos p hp]
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (heq | hbit); right; omega; left; exact hbit
    · rintro (hbit | rfl); right; exact hbit; left; rfl
  · rw [hst]; exact List.mem_cons.mpr (.inl rfl)

/-! ### Part 3: Relative Bitmask DFS Checker & Soundness -/

private def checkFast (m lo hi y V posD negD need : ℕ) : ℕ → Bool
  | 0 => Nat.beq need 0
  | s + 1 =>
    if Nat.beq need 0 then true
    else if Nat.blt hi lo then true
    else
      let k := findDescFast negD V y m
      if Nat.beq k 0 then false
      else
        let w := Nat.add m k
        let th := Nat.add w 129
        if Nat.blt (Nat.add hi y) th then
          let avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
          let h := firstZero avail 1 24
          if Nat.beq h 0 then false
          else
            let y' := Nat.add y h
            if Nat.blt 225 y' then false
            else
              let bit := Nat.shiftLeft 1 h
              checkFast m lo hi y' (Nat.lor V (Nat.shiftLeft 1 y')) (Nat.lor posD bit) negD
                (Nat.land need (Nat.xor 8190 bit)) s
        else if Nat.ble th (Nat.add lo y) then
          let nbit := Nat.shiftLeft 1 k
          let y' := Nat.sub y w
          checkFast m lo hi y' (Nat.lor V (Nat.shiftLeft 1 y')) posD (Nat.lor negD nbit) need s
        else
          let sp := Nat.sub th y
          let avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
          let h := firstZero avail 1 24
          if Nat.beq h 0 then false
          else
            let yr := Nat.add y h
            if Nat.blt 225 yr then false
            else
              let bit := Nat.shiftLeft 1 h
              let nbit := Nat.shiftLeft 1 k
              let yd := Nat.sub y w
              checkFast m lo (Nat.sub sp 1) yr (Nat.lor V (Nat.shiftLeft 1 yr)) (Nat.lor posD bit) negD
                (Nat.land need (Nat.xor 8190 bit)) s &&
              checkFast m sp hi yd (Nat.lor V (Nat.shiftLeft 1 yd)) posD (Nat.lor negD nbit) need s

private lemma checkFast_sound {a : ℕ} {d : ℤ} {m x_m : ℕ} :
    ∀ (s t lo hi y V posD negD need : ℕ),
      lo ≤ x_m → x_m ≤ hi →
      RelInv a d m x_m t y V posD negD →
      checkFast m lo hi y V posD negD need s = true →
      ∀ b : ℕ, 1 ≤ b → b ≤ 12 → bitOf need b = true →
        (b : ℤ) ∈ (state a d (t + s)).2 := by
  intro s
  induction s with
  | zero =>
    intro t lo hi y V posD negD need _ _ _ hchk b _ _ hb
    simp only [checkFast] at hchk
    have : need = 0 := by simpa using hchk
    subst this; rw [bitOf_zero] at hb; cases hb
  | succ s ih =>
    intro t lo hi y V posD negD need hlo hhi hinv hchk b hb1 hb2 hbit
    simp only [checkFast] at hchk
    by_cases hneed0 : Nat.beq need 0 = true
    · have : need = 0 := by simpa using hneed0
      subst this; rw [bitOf_zero] at hbit; cases hbit
    rw [if_neg hneed0] at hchk
    have hle : ¬ Nat.blt hi lo = true := by simp [Nat.blt_eq]; omega
    rw [if_neg hle] at hchk
    set k := findDescFast negD V y m with hk_def
    by_cases hk0 : Nat.beq k 0 = true
    · rw [if_pos hk0] at hchk; cases hchk
    rw [if_neg hk0] at hchk
    have hk_ne : k ≠ 0 := by intro h; exact hk0 (by simp [h])
    set w := Nat.add m k
    set th := Nat.add w 129
    by_cases hc1 : Nat.blt (Nat.add hi y) th = true
    · rw [if_pos hc1] at hchk
      set avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
      set h := firstZero avail 1 24 with hh_def
      by_cases hh0 : Nat.beq h 0 = true
      · rw [if_pos hh0] at hchk; cases hchk
      rw [if_neg hh0] at hchk
      have hh_ne : h ≠ 0 := by intro heq; exact hh0 (by simp [heq])
      by_cases hby : Nat.blt 225 (Nat.add y h) = true
      · rw [if_pos hby] at hchk; cases hchk
      rw [if_neg hby] at hchk
      have hcond : x_m + y < m + k + 129 := by
        simp [Nat.blt_eq, th, w] at hc1; omega
      have hbound : y + h ≤ 225 := by simp [Nat.blt_eq] at hby; omega
      obtain ⟨hinv', hmem⟩ := step_rel_rise hinv hk_def hk_ne hcond hh_def hh_ne hbound
      by_cases hbh : b = h
      · subst hbh
        have := state_snd_mono (a := a) (d := d) (z := (h : ℤ)) (t := t + 1) s hmem
        rwa [show t + 1 + s = t + (s + 1) by omega] at this
      · have hbit' : bitOf (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h))) b = true := by
          rw [bitOf_clear need h b hb1 hb2, hbit]; simp [hbh]
        have := ih (t + 1) lo hi (y + h) (Nat.lor V (Nat.shiftLeft 1 (y + h)))
          (Nat.lor posD (Nat.shiftLeft 1 h)) negD (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h)))
          hlo hhi hinv' hchk b hb1 hb2 hbit'
        rwa [show t + 1 + s = t + (s + 1) by omega] at this
    · rw [if_neg hc1] at hchk
      by_cases hc2 : Nat.ble th (Nat.add lo y) = true
      · rw [if_pos hc2] at hchk
        have hcond : m + k + 129 ≤ x_m + y := by
          simp [Nat.ble_eq, th, w] at hc2; omega
        have hinv' := step_rel_desc hinv hk_def hk_ne hcond
        have := ih (t + 1) lo hi (y - w) (Nat.lor V (Nat.shiftLeft 1 (y - w))) posD
          (Nat.lor negD (Nat.shiftLeft 1 k)) need hlo hhi hinv' hchk b hb1 hb2 hbit
        rwa [show t + 1 + s = t + (s + 1) by omega] at this
      · rw [if_neg hc2] at hchk
        set sp := Nat.sub th y
        set avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
        set h := firstZero avail 1 24 with hh_def
        by_cases hh0 : Nat.beq h 0 = true
        · rw [if_pos hh0] at hchk; cases hchk
        rw [if_neg hh0] at hchk
        have hh_ne : h ≠ 0 := by intro heq; exact hh0 (by simp [heq])
        by_cases hby : Nat.blt 225 (Nat.add y h) = true
        · rw [if_pos hby] at hchk; cases hchk
        rw [if_neg hby] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hbound : y + h ≤ 225 := by simp [Nat.blt_eq] at hby; omega
        have hsp_gt : lo < sp := by simp only [Nat.ble_eq, sp, th, w, nat_add_eq, nat_sub_eq] at hc2 ⊢; omega
        by_cases hxm_lt : x_m < sp
        · have hcond : x_m + y < m + k + 129 := by
            simp only [sp, th, w, nat_add_eq, nat_sub_eq] at hxm_lt ⊢
            have : y ≤ m + k + 129 := by simp only [Nat.blt_eq, th, w, nat_add_eq] at hc1; omega
            omega
          obtain ⟨hinv', hmem⟩ := step_rel_rise hinv hk_def hk_ne hcond hh_def hh_ne hbound
          by_cases hbh : b = h
          · subst hbh
            have := state_snd_mono (a := a) (d := d) (z := (h : ℤ)) (t := t + 1) s hmem
            rwa [show t + 1 + s = t + (s + 1) by omega] at this
          · have hbit' : bitOf (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h))) b = true := by
              rw [bitOf_clear need h b hb1 hb2, hbit]; simp [hbh]
            have := ih (t + 1) lo (sp - 1) (y + h) (Nat.lor V (Nat.shiftLeft 1 (y + h)))
              (Nat.lor posD (Nat.shiftLeft 1 h)) negD (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h)))
              hlo (by omega) hinv' hchk.1 b hb1 hb2 hbit'
            rwa [show t + 1 + s = t + (s + 1) by omega] at this
        · have hcond : m + k + 129 ≤ x_m + y := by
            simp only [sp, th, w, nat_add_eq, nat_sub_eq] at hxm_lt ⊢
            have : y ≤ m + k + 129 := by simp only [Nat.ble_eq, th, w, nat_add_eq] at hc2; omega
            omega
          have hinv' := step_rel_desc hinv hk_def hk_ne hcond
          have := ih (t + 1) sp hi (y - w) (Nat.lor V (Nat.shiftLeft 1 (y - w))) posD
            (Nat.lor negD (Nat.shiftLeft 1 k)) need (by omega) hhi hinv' hchk.2 b hb1 hb2 hbit
          rwa [show t + 1 + s = t + (s + 1) by omega] at this

/-! Special `d = 0` checker that simultaneously covers ALL `d ≥ 13` via `referenceTransfer`! -/

private def checkExtraD (m lo hi V0 posD : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let d := Nat.add 12 i
    let ok := if bitOf posD d then
        let bit := Nat.shiftLeft 1 d
        checkFast m lo hi 128 V0 bit 0 (Nat.land 8190 (Nat.xor 8190 bit)) 28
      else true
    ok && checkExtraD m lo hi V0 posD i

private lemma checkExtraD_sound {a m x_m lo hi V0 posD : ℕ}
    (hlo : lo ≤ x_m) (hhi : x_m ≤ hi) (hV0 : V0 = phase1Mask m)
    (hm_lt : tri m < a) (hxm : x_m = a - tri m) (hxm_le : x_m ≤ m + 1) (hm_le : m ≤ 78)
    (hchk : checkExtraD m lo hi V0 posD 13 = true) :
    ∀ d : ℕ, 12 ≤ d → d ≤ 24 → bitOf posD d = true →
      ∀ b : ℕ, 1 ≤ b → b ≤ 12 → b ≠ d → (b : ℤ) ∈ (state a (d : ℤ) (m + 28)).2 := by
  intro d hd1 hd2 hbit b hb1 hb2 hbd
  have hget : ∀ n : ℕ, checkExtraD m lo hi V0 posD n = true →
      ∀ i < n, bitOf posD (12 + i) = true →
        checkFast m lo hi 128 V0 (Nat.shiftLeft 1 (12 + i)) 0
          (Nat.land 8190 (Nat.xor 8190 (Nat.shiftLeft 1 (12 + i)))) 28 = true := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro hc i hi hb
      simp only [checkExtraD, Bool.and_eq_true, nat_add_eq] at hc
      by_cases hin : i = n
      · subst hin; rw [hb] at hc; simpa using hc.1
      · exact ih hc.2 i (by omega) hb
  have hcf := hget 13 hchk (d - 12) (by omega) (by simpa [show 12 + (d - 12) = d by omega] using hbit)
  rw [show 12 + (d - 12) = d by omega] at hcf
  have hinv0 : RelInv a (d : ℤ) m x_m m 128 V0 (Nat.shiftLeft 1 d) 0 := by
    have := phase1_RelInv a (d : ℤ) (by omega) m x_m hm_lt hxm hxm_le hm_le
    simpa [hV0, show d ≠ 0 by omega] using this
  have hnd : bitOf (Nat.land 8190 (Nat.xor 8190 (Nat.shiftLeft 1 d))) b = true := by
    rw [bitOf_clear 8190 d b hb1 hb2, bitOf_8190 hb1 hb2]; simp [hbd]
  exact checkFast_sound 28 m lo hi 128 V0 (Nat.shiftLeft 1 d) 0
    (Nat.land 8190 (Nat.xor 8190 (Nat.shiftLeft 1 d))) hlo hhi hinv0 hcf b hb1 hb2 hnd

private def checkFastD0 (m V0 lo hi y V posD negD need : ℕ) : ℕ → Bool
  | 0 => Nat.beq need 0 && checkExtraD m lo hi V0 posD 13
  | s + 1 =>
    if Nat.beq need 0 then checkExtraD m lo hi V0 posD 13
    else if Nat.blt hi lo then true
    else
      let k := findDescFast negD V y m
      if Nat.beq k 0 then false
      else
        let w := Nat.add m k
        let th := Nat.add w 129
        if Nat.blt (Nat.add hi y) th then
          let avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
          let h := firstZero avail 1 24
          if Nat.beq h 0 then false
          else
            let y' := Nat.add y h
            if Nat.blt 225 y' then false
            else
              let bit := Nat.shiftLeft 1 h
              checkFastD0 m V0 lo hi y' (Nat.lor V (Nat.shiftLeft 1 y')) (Nat.lor posD bit) negD
                (Nat.land need (Nat.xor 8190 bit)) s
        else if Nat.ble th (Nat.add lo y) then
          let nbit := Nat.shiftLeft 1 k
          let y' := Nat.sub y w
          checkFastD0 m V0 lo hi y' (Nat.lor V (Nat.shiftLeft 1 y')) posD (Nat.lor negD nbit) need s
        else
          let sp := Nat.sub th y
          let avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
          let h := firstZero avail 1 24
          if Nat.beq h 0 then false
          else
            let yr := Nat.add y h
            if Nat.blt 225 yr then false
            else
              let bit := Nat.shiftLeft 1 h
              let nbit := Nat.shiftLeft 1 k
              let yd := Nat.sub y w
              checkFastD0 m V0 lo (Nat.sub sp 1) yr (Nat.lor V (Nat.shiftLeft 1 yr)) (Nat.lor posD bit) negD
                (Nat.land need (Nat.xor 8190 bit)) s &&
              checkFastD0 m V0 sp hi yd (Nat.lor V (Nat.shiftLeft 1 yd)) posD (Nat.lor negD nbit) need s

private lemma checkFastD0_sound {a m x_m : ℕ}
    (hm_lt : tri m < a) (hxm : x_m = a - tri m) (hxm_le : x_m ≤ m + 1) (hm_le : m ≤ 78) :
    ∀ (s t lo hi y V posD negD need : ℕ),
      lo ≤ x_m → x_m ≤ hi → t + s ≤ m + 28 →
      (∀ q : ℕ, 25 ≤ q → bitOf posD q = false) →
      RelInv a 0 m x_m t y V posD negD →
      (∀ b : ℕ, 1 ≤ b → b ≤ 12 → bitOf need b = false → (b : ℤ) ∈ (state a 0 t).2) →
      checkFastD0 m (phase1Mask m) lo hi y V posD negD need s = true →
      ∀ (d : ℕ), (d = 0 ∨ 12 ≤ d) →
        ∀ b : ℕ, 1 ≤ b → b ≤ 12 → b ≠ d → (b : ℤ) ∈ (state a (d : ℤ) (m + 28)).2 := by
  intro s
  induction s with
  | zero =>
    intro t lo hi y V posD negD need hlo hhi hts hpos_lt hinv hdone hchk d hd b hb1 hb2 hbd
    simp only [checkFastD0, Bool.and_eq_true] at hchk
    have hneed0 : need = 0 := by simpa using hchk.1
    subst hneed0
    have hb0 : (b : ℤ) ∈ (state a 0 t).2 := hdone b hb1 hb2 (bitOf_zero b)
    have hb0' : (b : ℤ) ∈ (state a 0 (m + 28)).2 := by
      have := state_snd_mono (m + 28 - t) hb0; rwa [show t + (m + 28 - t) = m + 28 by omega] at this
    rcases hd with rfl | hd12
    · exact hb0'
    · by_cases hbit : bitOf posD d = true
      · have hd24 : d ≤ 24 := by by_contra hgt; have := hpos_lt d (by omega); rw [this] at hbit; cases hbit
        exact checkExtraD_sound hlo hhi rfl hm_lt hxm hxm_le hm_le hchk.2 d hd12 hd24 hbit b hb1 hb2 hbd
      · have hnot0 : (d : ℤ) ∉ (state a 0 t).2 := by
          rw [hinv.hD_pos d (by omega)]; exact hbit
        have hrt := referenceTransfer a (d : ℤ) (by omega) t hnot0
        have hbd' : (b : ℤ) ∈ (state a (d : ℤ) t).2 := (hrt.2 (b : ℤ) (by omega)).mpr (.inr hb0)
        have := state_snd_mono (m + 28 - t) hbd'; rwa [show t + (m + 28 - t) = m + 28 by omega] at this
  | succ s ih =>
    intro t lo hi y V posD negD need hlo hhi hts hpos_lt hinv hdone hchk d hd b hb1 hb2 hbd
    simp only [checkFastD0] at hchk
    by_cases hneed0 : Nat.beq need 0 = true
    · rw [if_pos hneed0] at hchk
      have hneed_eq : need = 0 := by simpa using hneed0
      subst hneed_eq
      have hb0 : (b : ℤ) ∈ (state a 0 t).2 := hdone b hb1 hb2 (bitOf_zero b)
      rcases hd with rfl | hd12
      · have := state_snd_mono (m + 28 - t) hb0; rwa [show t + (m + 28 - t) = m + 28 by omega] at this
      · by_cases hbit : bitOf posD d = true
        · have hd24 : d ≤ 24 := by by_contra hgt; have := hpos_lt d (by omega); rw [this] at hbit; cases hbit
          exact checkExtraD_sound hlo hhi rfl hm_lt hxm hxm_le hm_le hchk d hd12 hd24 hbit b hb1 hb2 hbd
        · have hnot0 : (d : ℤ) ∉ (state a 0 t).2 := by
            rw [hinv.hD_pos d (by omega)]; exact hbit
          have hrt := referenceTransfer a (d : ℤ) (by omega) t hnot0
          have hbd' : (b : ℤ) ∈ (state a (d : ℤ) t).2 := (hrt.2 (b : ℤ) (by omega)).mpr (.inr hb0)
          have := state_snd_mono (m + 28 - t) hbd'; rwa [show t + (m + 28 - t) = m + 28 by omega] at this
    rw [if_neg hneed0] at hchk
    have hle : ¬ Nat.blt hi lo = true := by simp [Nat.blt_eq]; omega
    rw [if_neg hle] at hchk
    set k := findDescFast negD V y m with hk_def
    by_cases hk0 : Nat.beq k 0 = true
    · rw [if_pos hk0] at hchk; cases hchk
    rw [if_neg hk0] at hchk
    have hk_ne : k ≠ 0 := by intro heq; exact hk0 (by simp [heq])
    set w := Nat.add m k
    set th := Nat.add w 129
    have pos_lt_upd : ∀ h : ℕ, h ≤ 24 → ∀ q : ℕ, 25 ≤ q → bitOf (Nat.lor posD (Nat.shiftLeft 1 h)) q = false := by
      intro h hh q hq
      rw [bitOf_lor, bitOf_shiftLeft_one, hpos_lt q hq]
      simp; omega
    by_cases hc1 : Nat.blt (Nat.add hi y) th = true
    · rw [if_pos hc1] at hchk
      set avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
      set h := firstZero avail 1 24 with hh_def
      by_cases hh0 : Nat.beq h 0 = true
      · rw [if_pos hh0] at hchk; cases hchk
      rw [if_neg hh0] at hchk
      have hh_ne : h ≠ 0 := by intro heq; exact hh0 (by simp [heq])
      by_cases hby : Nat.blt 225 (Nat.add y h) = true
      · rw [if_pos hby] at hchk; cases hchk
      rw [if_neg hby] at hchk
      have hcond : x_m + y < m + k + 129 := by simp [Nat.blt_eq, th, w] at hc1; omega
      have hbound : y + h ≤ 225 := by simp [Nat.blt_eq] at hby; omega
      have hh_le24 : h ≤ 24 := by
        have := (firstZero_spec avail 1 24 (hh_def ▸ hh_ne)).2.1; omega
      obtain ⟨hinv', hmem⟩ := step_rel_rise hinv hk_def hk_ne hcond hh_def hh_ne hbound
      have hdone' : ∀ b' : ℕ, 1 ≤ b' → b' ≤ 12 →
          bitOf (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h))) b' = false →
          (b' : ℤ) ∈ (state a 0 (t + 1)).2 := by
        intro b' hb1' hb2' hcl
        rw [bitOf_clear need h b' hb1' hb2'] at hcl
        by_cases hbh : b' = h
        · subst hbh; exact hmem
        · have : bitOf need b' = false := by simpa [hbh] using hcl
          exact state_snd_mono 1 (hdone b' hb1' hb2' this)
      exact ih (t + 1) lo hi (y + h) (Nat.lor V (Nat.shiftLeft 1 (y + h)))
        (Nat.lor posD (Nat.shiftLeft 1 h)) negD (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h)))
        hlo hhi (by omega) (pos_lt_upd h hh_le24) hinv' hdone' hchk d hd b hb1 hb2 hbd
    · rw [if_neg hc1] at hchk
      by_cases hc2 : Nat.ble th (Nat.add lo y) = true
      · rw [if_pos hc2] at hchk
        have hcond : m + k + 129 ≤ x_m + y := by simp [Nat.ble_eq, th, w] at hc2; omega
        have hinv' := step_rel_desc hinv hk_def hk_ne hcond
        have hdone' : ∀ b' : ℕ, 1 ≤ b' → b' ≤ 12 → bitOf need b' = false →
            (b' : ℤ) ∈ (state a 0 (t + 1)).2 :=
          fun b' hb1' hb2' hf => state_snd_mono 1 (hdone b' hb1' hb2' hf)
        exact ih (t + 1) lo hi (y - w) (Nat.lor V (Nat.shiftLeft 1 (y - w))) posD
          (Nat.lor negD (Nat.shiftLeft 1 k)) need hlo hhi (by omega) hpos_lt hinv' hdone' hchk d hd b hb1 hb2 hbd
      · rw [if_neg hc2] at hchk
        set sp := Nat.sub th y
        set avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
        set h := firstZero avail 1 24 with hh_def
        by_cases hh0 : Nat.beq h 0 = true
        · rw [if_pos hh0] at hchk; cases hchk
        rw [if_neg hh0] at hchk
        have hh_ne : h ≠ 0 := by intro heq; exact hh0 (by simp [heq])
        by_cases hby : Nat.blt 225 (Nat.add y h) = true
        · rw [if_pos hby] at hchk; cases hchk
        rw [if_neg hby] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hbound : y + h ≤ 225 := by simp [Nat.blt_eq] at hby; omega
        have hh_le24 : h ≤ 24 := by
          have := (firstZero_spec avail 1 24 (hh_def ▸ hh_ne)).2.1; omega
        have hsp_gt : lo < sp := by simp only [Nat.ble_eq, sp, th, w, nat_add_eq, nat_sub_eq] at hc2 ⊢; omega
        by_cases hxm_lt : x_m < sp
        · have hcond : x_m + y < m + k + 129 := by
            simp only [sp, th, w, nat_add_eq, nat_sub_eq] at hxm_lt ⊢
            have : y ≤ m + k + 129 := by simp only [Nat.blt_eq, th, w, nat_add_eq] at hc1; omega
            omega
          obtain ⟨hinv', hmem⟩ := step_rel_rise hinv hk_def hk_ne hcond hh_def hh_ne hbound
          have hdone' : ∀ b' : ℕ, 1 ≤ b' → b' ≤ 12 →
              bitOf (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h))) b' = false →
              (b' : ℤ) ∈ (state a 0 (t + 1)).2 := by
            intro b' hb1' hb2' hcl
            rw [bitOf_clear need h b' hb1' hb2'] at hcl
            by_cases hbh : b' = h
            · subst hbh; exact hmem
            · have : bitOf need b' = false := by simpa [hbh] using hcl
              exact state_snd_mono 1 (hdone b' hb1' hb2' this)
          exact ih (t + 1) lo (sp - 1) (y + h) (Nat.lor V (Nat.shiftLeft 1 (y + h)))
            (Nat.lor posD (Nat.shiftLeft 1 h)) negD (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h)))
            hlo (by omega) (by omega) (pos_lt_upd h hh_le24) hinv' hdone' hchk.1 d hd b hb1 hb2 hbd
        · have hcond : m + k + 129 ≤ x_m + y := by
            simp only [sp, th, w, nat_add_eq, nat_sub_eq] at hxm_lt ⊢
            have : y ≤ m + k + 129 := by simp only [Nat.ble_eq, th, w, nat_add_eq] at hc2; omega
            omega
          have hinv' := step_rel_desc hinv hk_def hk_ne hcond
          have hdone' : ∀ b' : ℕ, 1 ≤ b' → b' ≤ 12 → bitOf need b' = false →
              (b' : ℤ) ∈ (state a 0 (t + 1)).2 :=
            fun b' hb1' hb2' hf => state_snd_mono 1 (hdone b' hb1' hb2' hf)
          exact ih (t + 1) sp hi (y - w) (Nat.lor V (Nat.shiftLeft 1 (y - w))) posD
            (Nat.lor negD (Nat.shiftLeft 1 k)) need (by omega) hhi (by omega) hpos_lt hinv' hdone' hchk.2 d hd b hb1 hb2 hbd

/-! ### Part 4: `a = 0` Checker (zero-`sorry`, zero-`native_decide`) -/

private structure RelInv0 (d : ℤ) (t y V posD negD : ℕ) : Prop where
  hy_ge : 128 ≤ y
  hy_le : y ≤ 225
  hhead : (state 0 d t).1.getD 0 0 + 128 = y
  hV : ∀ i : ℕ, i < 256 → (bitOf V i = true ↔ ∃ v ∈ (state 0 d t).1, v + 128 = i)
  hD_neg : ∀ k : ℕ, 1 ≤ k → (-(k : ℤ) ∈ (state 0 d t).2 ↔ bitOf negD k = true)
  hD_pos : ∀ h : ℕ, 1 ≤ h → ((h : ℤ) ∈ (state 0 d t).2 ↔ bitOf posD h = true)

private lemma init_RelInv0 (d : ℤ) (hd : 0 ≤ d) :
    let dN := d.toNat
    let pos0 := if Nat.beq dN 0 then 0 else Nat.shiftLeft 1 dN
    RelInv0 d 0 128 (Nat.shiftLeft 1 128) pos0 0 := by
  intro dN pos0
  refine ⟨le_rfl, by omega, by simp [state], ?_, ?_, ?_⟩
  · intro i _; rw [bitOf_shiftLeft_one]; simp only [beq_iff_eq, state, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, rfl, by omega⟩
    · rintro ⟨v, rfl, hvi⟩; omega
  · intro k hk; rw [bitOf_zero]; simp [state]; omega
  · intro h hh
    simp only [state, List.mem_singleton]
    by_cases hd0 : dN = 0
    · have : pos0 = 0 := by simp [pos0, hd0]
      rw [this, bitOf_zero]; simp; omega
    · have : pos0 = Nat.shiftLeft 1 dN := by simp [pos0, hd0]
      rw [this, bitOf_shiftLeft_one]; simp only [beq_iff_eq]; omega

private def checkA0 (y V posD negD need : ℕ) : ℕ → Bool
  | 0 => Nat.beq need 0
  | s + 1 =>
    if Nat.beq need 0 then true
    else
      let k := findDescFast negD V y 0
      if Nat.beq k 0 then false
      else if Nat.ble (Nat.add k 129) y then
        let nbit := Nat.shiftLeft 1 k
        let y' := Nat.sub y k
        checkA0 y' (Nat.lor V (Nat.shiftLeft 1 y')) posD (Nat.lor negD nbit) need s
      else
        let avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
        let h := firstZero avail 1 24
        if Nat.beq h 0 then false
        else
          let y' := Nat.add y h
          if Nat.blt 225 y' then false
          else
            let bit := Nat.shiftLeft 1 h
            checkA0 y' (Nat.lor V (Nat.shiftLeft 1 y')) (Nat.lor posD bit) negD
              (Nat.land need (Nat.xor 8190 bit)) s

private lemma checkA0_sound {d : ℤ} :
    ∀ (s t y V posD negD need : ℕ),
      RelInv0 d t y V posD negD →
      checkA0 y V posD negD need s = true →
      ∀ b : ℕ, 1 ≤ b → b ≤ 12 → bitOf need b = true →
        (b : ℤ) ∈ (state 0 d (t + s)).2 := by
  intro s
  induction s with
  | zero =>
    intro t y V posD negD need _ hchk b _ _ hb
    simp only [checkA0] at hchk
    have : need = 0 := by simpa using hchk
    subst this; rw [bitOf_zero] at hb; cases hb
  | succ s ih =>
    intro t y V posD negD need hinv hchk b hb1 hb2 hbit
    simp only [checkA0] at hchk
    by_cases hneed0 : Nat.beq need 0 = true
    · have : need = 0 := by simpa using hneed0
      subst this; rw [bitOf_zero] at hbit; cases hbit
    rw [if_neg hneed0] at hchk
    set k := findDescFast negD V y 0 with hk_def
    by_cases hk0 : Nat.beq k 0 = true
    · rw [if_pos hk0] at hchk; cases hchk
    rw [if_neg hk0] at hchk
    have hk_ne : k ≠ 0 := by intro h; exact hk0 (by simp [h])
    obtain ⟨hk_pos, hk_le37, hk_notD, hk_notV, hk_min⟩ := findDescFast_spec negD V y 0 (hk_def ▸ hk_ne)
    rw [← hk_def] at hk_pos hk_le37 hk_notD hk_notV hk_min
    simp only [zero_add] at hk_notV hk_min
    set A := (state 0 d t).1
    set D := (state 0 d t).2
    set x := A.getD 0 0
    have hx_eq : x + 128 = y := hinv.hhead
    by_cases hc : Nat.ble (Nat.add k 129) y = true
    · rw [if_pos hc] at hchk
      have hcond : k + 129 ≤ y := by simpa [Nat.ble_eq] using hc
      set v := x - k
      have hy'_lt : y - k < 256 := by have := hinv.hy_le; omega
      have hv_notD : ((v : ℤ) - (x : ℤ)) ∉ D := by
        rw [show (v : ℤ) - (x : ℤ) = -(k : ℤ) by omega, hinv.hD_neg k hk_pos]; simp [hk_notD]
      have hv_notA : v ∉ A := by
        intro hmem; have := (hinv.hV (y - k) hy'_lt).mpr ⟨v, hmem, by omega⟩
        rw [hk_notV] at this; cases this
      have hg : Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) = v := by
        apply Nat.findGreatest_eq_iff.mpr
        refine ⟨by omega, fun _ => ⟨by omega, hv_notD, hv_notA⟩, ?_⟩
        intro u hu_gt hu_le hP
        rcases hk_min (x - u) (by omega) (by omega) with hd' | hv'
        · apply hP.2.1; rw [show (u : ℤ) - (x : ℤ) = -((x - u : ℕ) : ℤ) by omega, hinv.hD_neg _ (by omega)]
          exact hd'
        · apply hP.2.2
          obtain ⟨u', hu'm, hu'e⟩ := (hinv.hV (y - (x - u)) (by have := hinv.hy_le; omega)).mp (by simpa [zero_add] using hv')
          have : u' = u := by omega
          rwa [← this]
      have hst : state 0 d (t + 1) = (v :: A, (-(k : ℤ)) :: D) := by
        change step (A, D) = _; unfold step; simp only
        change (if Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) ≠ 0 then _ else _) = _
        rw [hg, if_pos (by omega), show (v : ℤ) - (x : ℤ) = -(k : ℤ) by omega]
      have hinv' : RelInv0 d (t + 1) (y - k) (Nat.lor V (Nat.shiftLeft 1 (y - k))) posD (Nat.lor negD (Nat.shiftLeft 1 k)) := by
        refine ⟨by omega, by have := hinv.hy_le; omega, by rw [hst, List.getD_cons_zero]; omega, ?_, ?_, ?_⟩
        · intro i hi; rw [hst, bitOf_lor, bitOf_shiftLeft_one]; simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (hVi | rfl)
            · obtain ⟨u, hu, hui⟩ := (hinv.hV i hi).mp hVi; exact ⟨u, List.mem_cons.mpr (.inr hu), hui⟩
            · exact ⟨v, List.mem_cons.mpr (.inl rfl), by omega⟩
          · rintro ⟨u, hu, hui⟩; rcases List.mem_cons.mp hu with rfl | hu
            · right; omega
            · left; exact (hinv.hV i hi).mpr ⟨u, hu, hui⟩
        · intro j hj; rw [hst, List.mem_cons, bitOf_lor, bitOf_shiftLeft_one, hinv.hD_neg j hj]
          simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (heq | hb); right; omega; left; exact hb
          · rintro (hb | rfl); right; exact hb; left; rfl
        · intro h hh; rw [hst, List.mem_cons, hinv.hD_pos h hh]
          constructor
          · rintro (heq | hb); omega; exact hb
          · intro hb; right; exact hb
      have := ih (t + 1) (y - k) (Nat.lor V (Nat.shiftLeft 1 (y - k))) posD (Nat.lor negD (Nat.shiftLeft 1 k))
        need hinv' hchk b hb1 hb2 hbit
      rwa [show t + 1 + s = t + (s + 1) by omega] at this
    · rw [if_neg hc] at hchk
      have hcond : y < k + 129 := by simp [Nat.ble_eq] at hc; omega
      set avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
      set h := firstZero avail 1 24 with hh_def
      by_cases hh0 : Nat.beq h 0 = true
      · rw [if_pos hh0] at hchk; cases hchk
      rw [if_neg hh0] at hchk
      have hh_ne : h ≠ 0 := by intro heq; exact hh0 (by simp [heq])
      by_cases hby : Nat.blt 225 (Nat.add y h) = true
      · rw [if_pos hby] at hchk; cases hchk
      rw [if_neg hby] at hchk
      obtain ⟨hh_pos, _, hh_free, hh_min⟩ := firstZero_spec avail 1 24 (hh_def ▸ hh_ne)
      rw [← hh_def] at hh_pos hh_free hh_min
      have hbound : y + h ≤ 225 := by simp [Nat.blt_eq] at hby; omega
      have hg : Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) = 0 := by
        apply Nat.findGreatest_eq_zero_iff.mpr
        intro u hu1 hu2 hP
        rcases hk_min (x - u) (by omega) (by omega) with hd' | hv'
        · apply hP.2.1; rw [show (u : ℤ) - (x : ℤ) = -((x - u : ℕ) : ℤ) by omega, hinv.hD_neg _ (by omega)]
          exact hd'
        · apply hP.2.2
          obtain ⟨u', hu'm, hu'e⟩ := (hinv.hV (y - (x - u)) (by have := hinv.hy_le; omega)).mp (by simpa [zero_add] using hv')
          have : u' = u := by omega
          rwa [← this]
      have havail_bit : ∀ u : ℕ, bitOf avail u = (bitOf posD (u + 1) || bitOf V (y + (u + 1))) := by
        intro u
        rw [bitOf_lor, bitOf_eq_testBit, bitOf_eq_testBit, nat_shr_eq, nat_shr_eq,
            Nat.testBit_shiftRight, Nat.testBit_shiftRight, ← bitOf_eq_testBit, ← bitOf_eq_testBit,
            show 1 + u = u + 1 by omega, show Nat.add y 1 + u = y + (u + 1) by rw [nat_add_eq]; omega]
      have hh_notD : (h : ℤ) ∉ D := by
        have hfr := hh_free; rw [havail_bit (h - 1), show h - 1 + 1 = h by omega] at hfr
        simp only [Bool.or_eq_false_iff] at hfr
        rw [hinv.hD_pos h hh_pos, hfr.1]; decide
      have hh_notA : x + h ∉ A := by
        have hfr := hh_free; rw [havail_bit (h - 1), show h - 1 + 1 = h by omega] at hfr
        simp only [Bool.or_eq_false_iff] at hfr
        intro hmem; have hbv := (hinv.hV (y + h) (by omega)).mpr ⟨x + h, hmem, by omega⟩
        rw [hfr.2] at hbv; cases hbv
      have hsInf : sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} = h := by
        apply le_antisymm
        · exact Nat.sInf_le ⟨hh_pos, hh_notD, hh_notA⟩
        · have hmem := Nat.sInf_mem (firstRising A D x)
          by_contra hlt; push Not at hlt
          have hmn := hh_min (sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} - 1) (by have := hmem.1; omega)
          rw [havail_bit, show sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} - 1 + 1 =
            sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} by have := hmem.1; omega] at hmn
          simp only [Bool.or_eq_true] at hmn
          rcases hmn with hp | hv
          · exact hmem.2.1 ((hinv.hD_pos _ hmem.1).mpr hp)
          · obtain ⟨u', hu'm, hu'e⟩ := (hinv.hV _ (by omega)).mp hv
            have : u' = x + sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} := by omega
            exact hmem.2.2 (this ▸ hu'm)
      have hst : state 0 d (t + 1) = ((x + h) :: A, (h : ℤ) :: D) := by
        change step (A, D) = _; unfold step; simp only
        change (if Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) ≠ 0 then _ else _) = _
        rw [hg, if_neg (by omega), hsInf]
      have hinv' : RelInv0 d (t + 1) (y + h) (Nat.lor V (Nat.shiftLeft 1 (y + h))) (Nat.lor posD (Nat.shiftLeft 1 h)) negD := by
        refine ⟨by omega, hbound, by rw [hst, List.getD_cons_zero]; omega, ?_, ?_, ?_⟩
        · intro i hi; rw [hst, bitOf_lor, bitOf_shiftLeft_one]; simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (hVi | rfl)
            · obtain ⟨u, hu, hui⟩ := (hinv.hV i hi).mp hVi; exact ⟨u, List.mem_cons.mpr (.inr hu), hui⟩
            · exact ⟨x + h, List.mem_cons.mpr (.inl rfl), by omega⟩
          · rintro ⟨u, hu, hui⟩; rcases List.mem_cons.mp hu with rfl | hu
            · right; omega
            · left; exact (hinv.hV i hi).mpr ⟨u, hu, hui⟩
        · intro j hj; rw [hst, List.mem_cons, hinv.hD_neg j hj]
          constructor
          · rintro (heq | hb); omega; exact hb
          · intro hb; right; exact hb
        · intro p hp; rw [hst, List.mem_cons, bitOf_lor, bitOf_shiftLeft_one, hinv.hD_pos p hp]
          simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (heq | hb); right; omega; left; exact hb
          · rintro (hb | rfl); right; exact hb; left; rfl
      by_cases hbh : b = h
      · subst hbh
        have := state_snd_mono (a := 0) (d := d) (z := (h : ℤ)) (t := t + 1) s (by rw [hst]; exact List.mem_cons.mpr (.inl rfl))
        rwa [show t + 1 + s = t + (s + 1) by omega] at this
      · have hbit' : bitOf (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h))) b = true := by
          rw [bitOf_clear need h b hb1 hb2, hbit]; simp [hbh]
        have := ih (t + 1) (y + h) (Nat.lor V (Nat.shiftLeft 1 (y + h))) (Nat.lor posD (Nat.shiftLeft 1 h)) negD
          (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h))) hinv' hchk b hb1 hb2 hbit'
        rwa [show t + 1 + s = t + (s + 1) by omega] at this

private def checkA0D0 (y V posD negD need : ℕ) : ℕ → Bool
  | 0 => Nat.beq need 0
  | s + 1 =>
    if Nat.beq need 0 then true
    else
      let k := findDescFast negD V y 0
      if Nat.beq k 0 then false
      else if Nat.ble (Nat.add k 129) y then
        let nbit := Nat.shiftLeft 1 k
        let y' := Nat.sub y k
        checkA0D0 y' (Nat.lor V (Nat.shiftLeft 1 y')) posD (Nat.lor negD nbit) need s
      else
        let avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
        let h := firstZero avail 1 13
        if Nat.beq h 0 then false
        else
          let y' := Nat.add y h
          if Nat.blt 225 y' then false
          else
            let bit := Nat.shiftLeft 1 h
            checkA0D0 y' (Nat.lor V (Nat.shiftLeft 1 y')) (Nat.lor posD bit) negD
              (Nat.land need (Nat.xor 8190 bit)) s

private lemma checkA0D0_sound :
    ∀ (s t y V posD negD need : ℕ),
      RelInv0 0 t y V posD negD →
      (∀ q : ℕ, 14 ≤ q → bitOf posD q = false) →
      (∀ b : ℕ, 1 ≤ b → b ≤ 12 → bitOf need b = false → (b : ℤ) ∈ (state 0 0 t).2) →
      checkA0D0 y V posD negD need s = true →
      ∀ (d : ℕ), (d = 0 ∨ 14 ≤ d) →
        ∀ b : ℕ, 1 ≤ b → b ≤ 12 → (b : ℤ) ∈ (state 0 (d : ℤ) (t + s)).2 := by
  intro s
  induction s with
  | zero =>
    intro t y V posD negD need hinv hpos_lt hdone hchk d hd b hb1 hb2
    simp only [checkA0D0] at hchk
    have : need = 0 := by simpa using hchk
    subst this
    have hb0 := hdone b hb1 hb2 (bitOf_zero b)
    rcases hd with rfl | hd14
    · simpa using hb0
    · have hnot0 : (d : ℤ) ∉ (state 0 0 t).2 := by
        rw [hinv.hD_pos d (by omega), hpos_lt d hd14]; decide
      simpa using ((referenceTransfer 0 (d : ℤ) (by omega) t hnot0).2 (b : ℤ) (by omega)).mpr (.inr hb0)
  | succ s ih =>
    intro t y V posD negD need hinv hpos_lt hdone hchk d hd b hb1 hb2
    simp only [checkA0D0] at hchk
    by_cases hneed0 : Nat.beq need 0 = true
    · have : need = 0 := by simpa using hneed0
      subst this
      have hb0 := hdone b hb1 hb2 (bitOf_zero b)
      rcases hd with rfl | hd14
      · have := state_snd_mono (s + 1) hb0; exact this
      · have hnot0 : (d : ℤ) ∉ (state 0 0 t).2 := by
          rw [hinv.hD_pos d (by omega), hpos_lt d hd14]; decide
        have hbd := ((referenceTransfer 0 (d : ℤ) (by omega) t hnot0).2 (b : ℤ) (by omega)).mpr (.inr hb0)
        exact state_snd_mono (s + 1) hbd
    rw [if_neg hneed0] at hchk
    set k := findDescFast negD V y 0 with hk_def
    by_cases hk0 : Nat.beq k 0 = true
    · rw [if_pos hk0] at hchk; cases hchk
    rw [if_neg hk0] at hchk
    have hk_ne : k ≠ 0 := by intro heq; exact hk0 (by simp [heq])
    obtain ⟨hk_pos, hk_le37, hk_notD, hk_notV, hk_min⟩ := findDescFast_spec negD V y 0 (hk_def ▸ hk_ne)
    rw [← hk_def] at hk_pos hk_le37 hk_notD hk_notV hk_min
    simp only [zero_add] at hk_notV hk_min
    set A := (state 0 0 t).1; set D := (state 0 0 t).2; set x := A.getD 0 0
    have hx_eq : x + 128 = y := hinv.hhead
    by_cases hc : Nat.ble (Nat.add k 129) y = true
    · rw [if_pos hc] at hchk
      have hcond : k + 129 ≤ y := by simpa [Nat.ble_eq] using hc
      set v := x - k
      have hy'_lt : y - k < 256 := by have := hinv.hy_le; omega
      have hv_notD : ((v : ℤ) - (x : ℤ)) ∉ D := by
        rw [show (v : ℤ) - (x : ℤ) = -(k : ℤ) by omega, hinv.hD_neg k hk_pos]; simp [hk_notD]
      have hv_notA : v ∉ A := by
        intro hmem; have := (hinv.hV (y - k) hy'_lt).mpr ⟨v, hmem, by omega⟩
        rw [hk_notV] at this; cases this
      have hg : Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) = v := by
        apply Nat.findGreatest_eq_iff.mpr
        refine ⟨by omega, fun _ => ⟨by omega, hv_notD, hv_notA⟩, ?_⟩
        intro u hu_gt hu_le hP
        rcases hk_min (x - u) (by omega) (by omega) with hd' | hv'
        · apply hP.2.1; rw [show (u : ℤ) - (x : ℤ) = -((x - u : ℕ) : ℤ) by omega, hinv.hD_neg _ (by omega)]
          exact hd'
        · apply hP.2.2
          obtain ⟨u', hu'm, hu'e⟩ := (hinv.hV (y - (x - u)) (by have := hinv.hy_le; omega)).mp (by simpa [zero_add] using hv')
          have : u' = u := by omega
          rwa [← this]
      have hst : state 0 0 (t + 1) = (v :: A, (-(k : ℤ)) :: D) := by
        change step (A, D) = _; unfold step; simp only
        change (if Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) ≠ 0 then _ else _) = _
        rw [hg, if_pos (by omega), show (v : ℤ) - (x : ℤ) = -(k : ℤ) by omega]
      have hinv' : RelInv0 0 (t + 1) (y - k) (Nat.lor V (Nat.shiftLeft 1 (y - k))) posD (Nat.lor negD (Nat.shiftLeft 1 k)) := by
        refine ⟨by omega, by have := hinv.hy_le; omega, by rw [hst, List.getD_cons_zero]; omega, ?_, ?_, ?_⟩
        · intro i hi; rw [hst, bitOf_lor, bitOf_shiftLeft_one]; simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (hVi | rfl)
            · obtain ⟨u, hu, hui⟩ := (hinv.hV i hi).mp hVi; exact ⟨u, List.mem_cons.mpr (.inr hu), hui⟩
            · exact ⟨v, List.mem_cons.mpr (.inl rfl), by omega⟩
          · rintro ⟨u, hu, hui⟩; rcases List.mem_cons.mp hu with rfl | hu
            · right; omega
            · left; exact (hinv.hV i hi).mpr ⟨u, hu, hui⟩
        · intro j hj; rw [hst, List.mem_cons, bitOf_lor, bitOf_shiftLeft_one, hinv.hD_neg j hj]
          simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (heq | hb); right; omega; left; exact hb
          · rintro (hb | rfl); right; exact hb; left; rfl
        · intro h hh; rw [hst, List.mem_cons, hinv.hD_pos h hh]
          constructor
          · rintro (heq | hb); omega; exact hb
          · intro hb; right; exact hb
      have hdone' : ∀ b' : ℕ, 1 ≤ b' → b' ≤ 12 → bitOf need b' = false → (b' : ℤ) ∈ (state 0 0 (t + 1)).2 :=
        fun b' hb1' hb2' hf => state_snd_mono 1 (hdone b' hb1' hb2' hf)
      have := ih (t + 1) (y - k) (Nat.lor V (Nat.shiftLeft 1 (y - k))) posD (Nat.lor negD (Nat.shiftLeft 1 k))
        need hinv' hpos_lt hdone' hchk d hd b hb1 hb2
      rwa [show t + 1 + s = t + (s + 1) by omega] at this
    · rw [if_neg hc] at hchk
      have hcond : y < k + 129 := by simp [Nat.ble_eq] at hc; omega
      set avail := Nat.lor (Nat.shiftRight posD 1) (Nat.shiftRight V (Nat.add y 1))
      set h := firstZero avail 1 13 with hh_def
      by_cases hh0 : Nat.beq h 0 = true
      · rw [if_pos hh0] at hchk; cases hchk
      rw [if_neg hh0] at hchk
      have hh_ne : h ≠ 0 := by intro heq; exact hh0 (by simp [heq])
      by_cases hby : Nat.blt 225 (Nat.add y h) = true
      · rw [if_pos hby] at hchk; cases hchk
      rw [if_neg hby] at hchk
      obtain ⟨hh_pos, hh_lt14, hh_free, hh_min⟩ := firstZero_spec avail 1 13 (hh_def ▸ hh_ne)
      rw [← hh_def] at hh_pos hh_lt14 hh_free hh_min
      have hbound : y + h ≤ 225 := by simp [Nat.blt_eq] at hby; omega
      have hg : Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) = 0 := by
        apply Nat.findGreatest_eq_zero_iff.mpr
        intro u hu1 hu2 hP
        rcases hk_min (x - u) (by omega) (by omega) with hd' | hv'
        · apply hP.2.1; rw [show (u : ℤ) - (x : ℤ) = -((x - u : ℕ) : ℤ) by omega, hinv.hD_neg _ (by omega)]
          exact hd'
        · apply hP.2.2
          obtain ⟨u', hu'm, hu'e⟩ := (hinv.hV (y - (x - u)) (by have := hinv.hy_le; omega)).mp (by simpa [zero_add] using hv')
          have : u' = u := by omega
          rwa [← this]
      have havail_bit : ∀ u : ℕ, bitOf avail u = (bitOf posD (u + 1) || bitOf V (y + (u + 1))) := by
        intro u
        rw [bitOf_lor, bitOf_eq_testBit, bitOf_eq_testBit, nat_shr_eq, nat_shr_eq,
            Nat.testBit_shiftRight, Nat.testBit_shiftRight, ← bitOf_eq_testBit, ← bitOf_eq_testBit,
            show 1 + u = u + 1 by omega, show Nat.add y 1 + u = y + (u + 1) by rw [nat_add_eq]; omega]
      have hh_notD : (h : ℤ) ∉ D := by
        have hfr := hh_free; rw [havail_bit (h - 1), show h - 1 + 1 = h by omega] at hfr
        simp only [Bool.or_eq_false_iff] at hfr
        rw [hinv.hD_pos h hh_pos, hfr.1]; decide
      have hh_notA : x + h ∉ A := by
        have hfr := hh_free; rw [havail_bit (h - 1), show h - 1 + 1 = h by omega] at hfr
        simp only [Bool.or_eq_false_iff] at hfr
        intro hmem; have hbv := (hinv.hV (y + h) (by omega)).mpr ⟨x + h, hmem, by omega⟩
        rw [hfr.2] at hbv; cases hbv
      have hsInf : sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} = h := by
        apply le_antisymm
        · exact Nat.sInf_le ⟨hh_pos, hh_notD, hh_notA⟩
        · have hmem := Nat.sInf_mem (firstRising A D x)
          by_contra hlt; push Not at hlt
          have hmn := hh_min (sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} - 1) (by have := hmem.1; omega)
          rw [havail_bit, show sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} - 1 + 1 =
            sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} by have := hmem.1; omega] at hmn
          simp only [Bool.or_eq_true] at hmn
          rcases hmn with hp | hv
          · exact hmem.2.1 ((hinv.hD_pos _ hmem.1).mpr hp)
          · obtain ⟨u', hu'm, hu'e⟩ := (hinv.hV _ (by omega)).mp hv
            have : u' = x + sInf {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A} := by omega
            exact hmem.2.2 (this ▸ hu'm)
      have hst : state 0 0 (t + 1) = ((x + h) :: A, (h : ℤ) :: D) := by
        change step (A, D) = _; unfold step; simp only
        change (if Nat.findGreatest (fun u => 1 ≤ u ∧ ((u : ℤ) - (x : ℤ)) ∉ D ∧ u ∉ A) (x - 1) ≠ 0 then _ else _) = _
        rw [hg, if_neg (by omega), hsInf]
      have hinv' : RelInv0 0 (t + 1) (y + h) (Nat.lor V (Nat.shiftLeft 1 (y + h))) (Nat.lor posD (Nat.shiftLeft 1 h)) negD := by
        refine ⟨by omega, hbound, by rw [hst, List.getD_cons_zero]; omega, ?_, ?_, ?_⟩
        · intro i hi; rw [hst, bitOf_lor, bitOf_shiftLeft_one]; simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (hVi | rfl)
            · obtain ⟨u, hu, hui⟩ := (hinv.hV i hi).mp hVi; exact ⟨u, List.mem_cons.mpr (.inr hu), hui⟩
            · exact ⟨x + h, List.mem_cons.mpr (.inl rfl), by omega⟩
          · rintro ⟨u, hu, hui⟩; rcases List.mem_cons.mp hu with rfl | hu
            · right; omega
            · left; exact (hinv.hV i hi).mpr ⟨u, hu, hui⟩
        · intro j hj; rw [hst, List.mem_cons, hinv.hD_neg j hj]
          constructor
          · rintro (heq | hb); omega; exact hb
          · intro hb; right; exact hb
        · intro p hp; rw [hst, List.mem_cons, bitOf_lor, bitOf_shiftLeft_one, hinv.hD_pos p hp]
          simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (heq | hb); right; omega; left; exact hb
          · rintro (hb | rfl); right; exact hb; left; rfl
      have hpos_lt' : ∀ q : ℕ, 14 ≤ q → bitOf (Nat.lor posD (Nat.shiftLeft 1 h)) q = false := by
        intro q hq; rw [bitOf_lor, bitOf_shiftLeft_one, hpos_lt q hq]; simp; omega
      have hdone' : ∀ b' : ℕ, 1 ≤ b' → b' ≤ 12 →
          bitOf (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h))) b' = false →
          (b' : ℤ) ∈ (state 0 0 (t + 1)).2 := by
        intro b' hb1' hb2' hcl
        rw [bitOf_clear need h b' hb1' hb2'] at hcl
        by_cases hbh : b' = h
        · subst hbh; rw [hst]; exact List.mem_cons.mpr (.inl rfl)
        · exact state_snd_mono 1 (hdone b' hb1' hb2' (by simpa [hbh] using hcl))
      have := ih (t + 1) (y + h) (Nat.lor V (Nat.shiftLeft 1 (y + h))) (Nat.lor posD (Nat.shiftLeft 1 h)) negD
        (Nat.land need (Nat.xor 8190 (Nat.shiftLeft 1 h))) hinv' hpos_lt' hdone' hchk d hd b hb1 hb2
      rwa [show t + 1 + s = t + (s + 1) by omega] at this

private def checkA0All : ℕ → Bool
  | 0 => true
  | d + 1 =>
    let bit := Nat.shiftLeft 1 d
    checkA0 128 (Nat.shiftLeft 1 128) bit 0 (Nat.land 8190 (Nat.xor 8190 bit)) 25 &&
    checkA0All d

set_option maxRecDepth 10000 in
private lemma a0_table : checkA0All 14 = true := by rfl

set_option maxRecDepth 10000 in
private lemma a0_d0_table : checkA0D0 128 (Nat.shiftLeft 1 128) 0 0 8190 25 = true := by rfl

private lemma a0_all (d : ℤ) (hd : 0 ≤ d) (b : ℕ) (hb1 : 1 ≤ b) (hb2 : b ≤ 12) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 107 ∧ dSeq 0 d j = (b : ℤ) := by
  by_cases hdb : d = (b : ℤ)
  · obtain ⟨j, hj1, hj_le, hj_eq⟩ := pointIndex 0 d d 0 (seedMem 0 d 0)
    exact ⟨j, hj1, by omega, by rw [hj_eq, hdb]⟩
  have hget : ∀ n : ℕ, checkA0All n = true → ∀ d' < n,
      checkA0 128 (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 d') 0
        (Nat.land 8190 (Nat.xor 8190 (Nat.shiftLeft 1 d'))) 25 = true := by
    intro n
    induction n with
    | zero => intro _ d' hd'; omega
    | succ n ih =>
      intro hc d' hd'
      simp only [checkA0All, Bool.and_eq_true] at hc
      by_cases hdn : d' = n
      · subst hdn; exact hc.1
      · exact ih hc.2 d' (by omega)
  set dN := d.toNat
  have hd_eq : (dN : ℤ) = d := by omega
  rw [← hd_eq]
  have hmem : (b : ℤ) ∈ (state 0 (dN : ℤ) 25).2 := by
    by_cases hd_d0 : dN = 0 ∨ 14 ≤ dN
    · have hinv0 : RelInv0 0 0 128 (Nat.shiftLeft 1 128) 0 0 := by
        simpa using init_RelInv0 0 le_rfl
      exact checkA0D0_sound 25 0 128 (Nat.shiftLeft 1 128) 0 0 8190 hinv0
        (fun _ _ => bitOf_zero _)
        (fun b' hb1' hb2' hf => by rw [bitOf_8190 hb1' hb2'] at hf; cases hf)
        a0_d0_table dN hd_d0 b hb1 hb2
    · have hd1 : 1 ≤ dN := by omega
      have hd13 : dN < 14 := by omega
      have hc := hget 14 a0_table dN hd13
      have hinv : RelInv0 (dN : ℤ) 0 128 (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 dN) 0 := by
        simpa [show dN ≠ 0 by omega] using init_RelInv0 (dN : ℤ) (by omega)
      have hbit : bitOf (Nat.land 8190 (Nat.xor 8190 (Nat.shiftLeft 1 dN))) b = true := by
        rw [bitOf_clear 8190 dN b hb1 hb2, bitOf_8190 hb1 hb2]; simp; omega
      exact checkA0_sound 25 0 128 (Nat.shiftLeft 1 128) (Nat.shiftLeft 1 dN) 0
        (Nat.land 8190 (Nat.xor 8190 (Nat.shiftLeft 1 dN))) hinv hc b hb1 hb2 hbit
  obtain ⟨j, hj1, hj_le, hj_eq⟩ := pointIndex 0 (dN : ℤ) (b : ℤ) 25 hmem
  exact ⟨j, hj1, by omega, hj_eq⟩

/-! ### Part 5: Per-Band Kernel Certificates (`by rfl`, ZERO `native_decide`!) -/

private def checkM (m d : ℕ) : Bool :=
  let V0 := phase1Mask m
  if Nat.beq d 0 then
    checkFastD0 m V0 1 (Nat.add m 1) 128 V0 0 0 8190 28
  else
    let bit := Nat.shiftLeft 1 d
    checkFast m 1 (Nat.add m 1) 128 V0 bit 0 (Nat.land 8190 (Nat.xor 8190 bit)) 28

private def checkRange (d lo : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => checkM lo d && checkRange d (Nat.add lo 1) count

private def checkBand (lo count : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => checkRange d lo count && checkBand lo count d

set_option maxRecDepth 20000 in
private lemma h3_b0 : checkBand 0 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b1 : checkBand 5 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b2 : checkBand 10 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b3 : checkBand 15 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b4 : checkBand 20 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b5 : checkBand 25 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b6 : checkBand 30 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b7 : checkBand 35 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b8 : checkBand 40 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b9 : checkBand 45 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b10 : checkBand 50 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b11 : checkBand 55 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b12 : checkBand 60 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b13 : checkBand 65 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b14 : checkBand 70 5 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma h3_b15 : checkBand 75 4 12 = true := by rfl

private lemma checkBand_get {lo count : ℕ} :
    ∀ {n : ℕ}, checkBand lo count n = true →
      ∀ d < n, ∀ m, lo ≤ m → m < lo + count → checkM m d = true := by
  intro n
  induction n with
  | zero => intro _ d hd; omega
  | succ n ih =>
    intro h d hd m hm1 hm2
    simp only [checkBand, Bool.and_eq_true] at h
    by_cases hdn : d = n
    · subst hdn
      have hr : ∀ {l c : ℕ}, checkRange d l c = true → ∀ m', l ≤ m' → m' < l + c → checkM m' d = true := by
        intro l c
        induction c generalizing l with
        | zero => intro _ m' h1 h2; omega
        | succ c ihc =>
          intro hr m' h1 h2
          simp only [checkRange, Bool.and_eq_true, nat_add_eq] at hr
          by_cases hml : m' = l
          · subst hml; exact hr.1
          · exact ihc hr.2 m' (by omega) (by omega)
      exact hr h.1 m hm1 hm2
    · exact ih h.2 d (by omega) m hm1 hm2

private lemma h3_checkM (m d : ℕ) (hm : m ≤ 78) (hd : d ≤ 11) : checkM m d = true := by
  by_cases h0 : m < 5
  · exact checkBand_get h3_b0 d (by omega) m (by omega) (by omega)
  · by_cases h1 : m < 10
    · exact checkBand_get h3_b1 d (by omega) m (by omega) (by omega)
    · by_cases h2 : m < 15
      · exact checkBand_get h3_b2 d (by omega) m (by omega) (by omega)
      · by_cases h3 : m < 20
        · exact checkBand_get h3_b3 d (by omega) m (by omega) (by omega)
        · by_cases h4 : m < 25
          · exact checkBand_get h3_b4 d (by omega) m (by omega) (by omega)
          · by_cases h5 : m < 30
            · exact checkBand_get h3_b5 d (by omega) m (by omega) (by omega)
            · by_cases h6 : m < 35
              · exact checkBand_get h3_b6 d (by omega) m (by omega) (by omega)
              · by_cases h7 : m < 40
                · exact checkBand_get h3_b7 d (by omega) m (by omega) (by omega)
                · by_cases h8 : m < 45
                  · exact checkBand_get h3_b8 d (by omega) m (by omega) (by omega)
                  · by_cases h9 : m < 50
                    · exact checkBand_get h3_b9 d (by omega) m (by omega) (by omega)
                    · by_cases h10 : m < 55
                      · exact checkBand_get h3_b10 d (by omega) m (by omega) (by omega)
                      · by_cases h11 : m < 60
                        · exact checkBand_get h3_b11 d (by omega) m (by omega) (by omega)
                        · by_cases h12 : m < 65
                          · exact checkBand_get h3_b12 d (by omega) m (by omega) (by omega)
                          · by_cases h13 : m < 70
                            · exact checkBand_get h3_b13 d (by omega) m (by omega) (by omega)
                            · by_cases h14 : m < 75
                              · exact checkBand_get h3_b14 d (by omega) m (by omega) (by omega)
                              · exact checkBand_get h3_b15 d (by omega) m (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1.H3 := by
  intro a d b hd hb1 hb2
  by_cases hdb : d = (b : ℤ)
  · obtain ⟨j, hj1, hj_le, hj_eq⟩ := pointIndex a d d 0 (seedMem a d 0)
    exact ⟨j, hj1, by omega, by rw [hj_eq, hdb]⟩
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨j, hj1, hj_le, hj_eq⟩ := a0_all d hd b hb1 hb2
    exact ⟨j, hj1, by omega, hj_eq⟩
  have ha_pos : 0 < a := by omega
  obtain ⟨m, hm_lt, hm_le⟩ := exists_m a ha_pos
  by_cases hbm : b * (b + 1) / 2 + 1 ≤ m
  · exact analytic_large_m a d b m hd hb1 hm_lt hm_le hbm
  have hm_le78 : m ≤ 78 := by
    have : b * (b + 1) ≤ 12 * 13 := Nat.mul_le_mul hb2 (by omega)
    omega
  set x_m := a - tri m with hxm_def
  have hxm_pos : 1 ≤ x_m := by omega
  have hxm_le : x_m ≤ m + 1 := by have := tri_succ m; omega
  set dN := d.toNat with hdN_def
  have hd_eq : (dN : ℤ) = d := by omega
  rw [← hd_eq]
  have hmem : (b : ℤ) ∈ (state a (dN : ℤ) (m + 28)).2 := by
    by_cases hd_small : dN = 0 ∨ 12 ≤ dN
    · have hcm : checkFastD0 m (phase1Mask m) 1 (m + 1) 128 (phase1Mask m) 0 0 8190 28 = true := by
        have := h3_checkM m 0 hm_le78 (by omega)
        simpa [checkM] using this
      have hinv0 : RelInv a 0 m x_m m 128 (phase1Mask m) 0 0 := by
        simpa using phase1_RelInv a 0 le_rfl m x_m hm_lt hxm_def hxm_le hm_le78
      have hbd : b ≠ dN := by intro h; apply hdb; omega
      exact checkFastD0_sound hm_lt hxm_def hxm_le hm_le78 28 m 1 (m + 1) 128 (phase1Mask m) 0 0 8190
        hxm_pos hxm_le (by omega) (fun _ _ => bitOf_zero _) hinv0
        (fun b' hb1' hb2' hf => by rw [bitOf_8190 hb1' hb2'] at hf; cases hf) hcm dN hd_small b hb1 hb2 hbd
    · have hd1 : 1 ≤ dN := by omega
      have hd11 : dN ≤ 11 := by omega
      have hcm : checkFast m 1 (m + 1) 128 (phase1Mask m) (Nat.shiftLeft 1 dN) 0
          (Nat.land 8190 (Nat.xor 8190 (Nat.shiftLeft 1 dN))) 28 = true := by
        have := h3_checkM m dN hm_le78 hd11
        simpa [checkM, show dN ≠ 0 by omega] using this
      have hinv0 : RelInv a (dN : ℤ) m x_m m 128 (phase1Mask m) (Nat.shiftLeft 1 dN) 0 := by
        simpa [show dN ≠ 0 by omega] using
          phase1_RelInv a (dN : ℤ) (by omega) m x_m hm_lt hxm_def hxm_le hm_le78
      have hbit : bitOf (Nat.land 8190 (Nat.xor 8190 (Nat.shiftLeft 1 dN))) b = true := by
        rw [bitOf_clear 8190 dN b hb1 hb2, bitOf_8190 hb1 hb2]; simp; omega
      exact checkFast_sound 28 m 1 (m + 1) 128 (phase1Mask m) (Nat.shiftLeft 1 dN) 0
        (Nat.land 8190 (Nat.xor 8190 (Nat.shiftLeft 1 dN))) hxm_pos hxm_le hinv0 hcm b hb1 hb2 hbit
  obtain ⟨j, hj1, hj_le, hj_eq⟩ := pointIndex a (dN : ℤ) (b : ℤ) (m + 28) hmem
  exact ⟨j, hj1, by omega, hj_eq⟩
