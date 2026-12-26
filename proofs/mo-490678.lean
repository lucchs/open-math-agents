import OMAStatements.S_mo_490678

open CategoryTheory

namespace OMA_mo_490678_Proof

open OMA.S_mo_490678

/-- Index set of `n`-element finite subsets of `ℕ`. -/
abbrev Idx (n : ℕ) : Type := {s : Finset ℕ // s.card = n}

/-- Number of elements of `s` strictly smaller than `i`. -/
def rankIn (s : Finset ℕ) (i : ℕ) : ℕ :=
  (s.filter (· < i)).card

private lemma rankIn_erase_of_lt {s : Finset ℕ} {i j : ℕ} (hij : i < j) :
    rankIn (s.erase j) i = rankIn s i := by
  unfold rankIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hxi⟩
    exact ⟨hx, hxi⟩
  · rintro ⟨hx, hxi⟩
    exact ⟨⟨ne_of_lt (lt_trans hxi hij), hx⟩, hxi⟩

private lemma rankIn_erase_add_one {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (hij : i < j) :
    rankIn (s.erase i) j + 1 = rankIn s j := by
  unfold rankIn
  have hmem : i ∈ s.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
  have hfilt : (s.erase i).filter (· < j) = (s.filter (· < j)).erase i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt, Finset.card_erase_add_one hmem]

private lemma sign_cancel {A : Type} [CommRing A] {s : Finset ℕ} {i j : ℕ}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    (-1 : A) ^ rankIn s i * (-1 : A) ^ rankIn (s.erase i) j +
      (-1 : A) ^ rankIn s j * (-1 : A) ^ rankIn (s.erase j) i = 0 := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [rankIn_erase_of_lt hij, ← rankIn_erase_add_one hi hij, pow_succ]
    ring
  · rw [rankIn_erase_of_lt hji, ← rankIn_erase_add_one hj hji, pow_succ]
    ring

/-! ### Part 1: Generic infinite Koszul complex over a commutative ring -/

private noncomputable def koszulDiffBasis {A : Type} [CommRing A] (a : ℕ → A) {n : ℕ}
    (s : Idx (n + 1)) : Idx n →₀ A :=
  ∑ i ∈ s.1,
    if h : i ∈ s.1 then
      Finsupp.single
        ⟨s.1.erase i, by rw [Finset.card_erase_of_mem h, s.2]; exact Nat.add_sub_cancel n 1⟩
        ((-1 : A) ^ rankIn s.1 i * a i)
    else 0

private noncomputable def koszulDiff {A : Type} [CommRing A] (a : ℕ → A) (n : ℕ) :
    (Idx (n + 1) →₀ A) →ₗ[A] (Idx n →₀ A) :=
  Finsupp.lsum A fun s => (LinearMap.id (R := A)).smulRight (koszulDiffBasis a s)

private lemma koszulDiff_single {A : Type} [CommRing A] (a : ℕ → A) (n : ℕ)
    (s : Idx (n + 1)) (r : A) :
    koszulDiff a n (Finsupp.single s r) = r • koszulDiffBasis a s := by
  simp [koszulDiff, Finsupp.lsum_single]

private lemma koszulDiff_koszulDiffBasis {A : Type} [CommRing A] (a : ℕ → A) (n : ℕ)
    (s : Idx (n + 2)) :
    koszulDiff a n (koszulDiffBasis a s) = 0 := by
  unfold koszulDiffBasis
  rw [map_sum]
  let term : ℕ × ℕ → Idx n →₀ A := fun p =>
    if h : p.1 ∈ s.1 ∧ p.2 ∈ s.1 ∧ p.2 ≠ p.1 then
      Finsupp.single
        ⟨(s.1.erase p.1).erase p.2, by
          have hp2 : p.2 ∈ s.1.erase p.1 := Finset.mem_erase.mpr ⟨h.2.2, h.2.1⟩
          rw [Finset.card_erase_of_mem hp2, Finset.card_erase_of_mem h.1, s.2]
          omega⟩
        (((-1 : A) ^ rankIn s.1 p.1 * a p.1) * ((-1 : A) ^ rankIn (s.1.erase p.1) p.2 * a p.2))
    else 0
  have houter :
      (∑ i ∈ s.1, koszulDiff a n
        (if h : i ∈ s.1 then
          Finsupp.single
            ⟨s.1.erase i, by rw [Finset.card_erase_of_mem h, s.2]; exact Nat.add_sub_cancel (n + 1) 1⟩
            ((-1 : A) ^ rankIn s.1 i * a i)
        else 0)) = ∑ i ∈ s.1, ∑ j ∈ s.1, term (i, j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos hi, koszulDiff_single]
    unfold koszulDiffBasis
    rw [Finset.smul_sum]
    have hsub :
        (∑ j ∈ s.1.erase i,
          ((-1 : A) ^ rankIn s.1 i * a i) •
            if h : j ∈ s.1.erase i then
              Finsupp.single
                ⟨(s.1.erase i).erase j, by
                  rw [Finset.card_erase_of_mem h, Finset.card_erase_of_mem hi, s.2]
                  omega⟩
                ((-1 : A) ^ rankIn (s.1.erase i) j * a j)
            else 0) =
        ∑ j ∈ s.1.erase i, term (i, j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≠ i ∧ j ∈ s.1 := Finset.mem_erase.mp hj
      rw [dif_pos hj, Finsupp.smul_single, smul_eq_mul]
      dsimp only [term]
      rw [dif_pos ⟨hi, hj'.2, hj'.1⟩]
    rw [hsub]
    apply Finset.sum_subset (Finset.erase_subset i s.1)
    intro j hj hne
    have hji : j = i := by
      by_contra h
      exact hne (Finset.mem_erase.mpr ⟨h, hj⟩)
    dsimp only [term]
    rw [dif_neg]
    intro hc
    exact hc.2.2 hji
  rw [houter, ← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    have hp12 := Finset.mem_product.mp hp
    by_cases hne : p.2 = p.1
    · dsimp only [term]
      rw [dif_neg (fun hc => hc.2.2 hne), dif_neg (fun hc => hc.2.2 hne.symm), add_zero]
    · have h1 : p.1 ∈ s.1 ∧ p.2 ∈ s.1 ∧ p.2 ≠ p.1 := ⟨hp12.1, hp12.2, hne⟩
      have h2 : p.2 ∈ s.1 ∧ p.1 ∈ s.1 ∧ p.1 ≠ p.2 := ⟨hp12.2, hp12.1, Ne.symm hne⟩
      dsimp only [term]
      rw [dif_pos h1, dif_pos h2]
      have hset :
          (⟨(s.1.erase p.2).erase p.1, by
            have hp1 : p.1 ∈ s.1.erase p.2 := Finset.mem_erase.mpr ⟨Ne.symm hne, hp12.1⟩
            rw [Finset.card_erase_of_mem hp1, Finset.card_erase_of_mem hp12.2, s.2]
            omega⟩ : Idx n) =
          ⟨(s.1.erase p.1).erase p.2, by
            have hp2 : p.2 ∈ s.1.erase p.1 := Finset.mem_erase.mpr ⟨hne, hp12.2⟩
            rw [Finset.card_erase_of_mem hp2, Finset.card_erase_of_mem hp12.1, s.2]
            omega⟩ := by
        apply Subtype.ext
        exact Finset.erase_right_comm
      rw [hset, ← Finsupp.single_add]
      have hcoeff :
          ((-1 : A) ^ rankIn s.1 p.1 * a p.1) * ((-1 : A) ^ rankIn (s.1.erase p.1) p.2 * a p.2) +
            ((-1 : A) ^ rankIn s.1 p.2 * a p.2) * ((-1 : A) ^ rankIn (s.1.erase p.2) p.1 * a p.1) = 0 := by
        have hsc := sign_cancel (A := A) hp12.1 hp12.2 (Ne.symm hne)
        calc
          ((-1 : A) ^ rankIn s.1 p.1 * a p.1) * ((-1 : A) ^ rankIn (s.1.erase p.1) p.2 * a p.2) +
              ((-1 : A) ^ rankIn s.1 p.2 * a p.2) * ((-1 : A) ^ rankIn (s.1.erase p.2) p.1 * a p.1)
            = ((-1 : A) ^ rankIn s.1 p.1 * (-1 : A) ^ rankIn (s.1.erase p.1) p.2 +
                (-1 : A) ^ rankIn s.1 p.2 * (-1 : A) ^ rankIn (s.1.erase p.2) p.1) *
                (a p.1 * a p.2) := by ring
          _ = 0 * (a p.1 * a p.2) := by rw [hsc]
          _ = 0 := zero_mul _
      rw [hcoeff, Finsupp.single_zero]
  · intro p _ hne
    intro heq
    have h12 : p.2 = p.1 := congrArg Prod.fst heq
    apply hne
    dsimp only [term]
    rw [dif_neg (fun hc => hc.2.2 h12)]
  · intro p hp
    have hp12 := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨hp12.2, hp12.1⟩
  · intro p _
    rfl

private lemma koszulDiff_comp_koszulDiff {A : Type} [CommRing A] (a : ℕ → A) (n : ℕ)
    (x : Idx (n + 2) →₀ A) :
    koszulDiff a n (koszulDiff a (n + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s r =>
    rw [koszulDiff_single, map_smul, koszulDiff_koszulDiffBasis, smul_zero]

private lemma mapRange_koszulDiff {A C : Type} [CommRing A] [CommRing C]
    (f : A →+* C) (a : ℕ → A) (c : ℕ → C) (hf : ∀ i, f (a i) = c i)
    (n : ℕ) (w : Idx (n + 1) →₀ A) :
    Finsupp.mapRange.addMonoidHom f.toAddMonoidHom (koszulDiff a n w) =
      koszulDiff c n (Finsupp.mapRange.addMonoidHom f.toAddMonoidHom w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single s r =>
    change Finsupp.mapRange.addMonoidHom f.toAddMonoidHom (koszulDiff a n (Finsupp.single s r)) =
      koszulDiff c n (Finsupp.mapRange f f.map_zero (Finsupp.single s r))
    rw [Finsupp.mapRange_single, koszulDiff_single, koszulDiff_single]
    unfold koszulDiffBasis
    rw [Finset.smul_sum, Finset.smul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos hi, dif_pos hi, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
    change Finsupp.mapRange f f.map_zero (Finsupp.single _ _) = _
    rw [Finsupp.mapRange_single]
    congr 1
    simp [map_mul, map_pow, map_neg, map_one, hf i]

/-! ### Part 2: Variable splitting (`zeroVar` and `divVar`) on `MvPolynomial` -/

private noncomputable def zeroVar {σ : Type} [DecidableEq σ] {k : Type} [CommRing k] (v : σ) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun u => if u = v then 0 else MvPolynomial.X u)

private lemma zeroVar_monomial {σ : Type} [DecidableEq σ] {k : Type} [CommRing k]
    (v : σ) (m : σ →₀ ℕ) (c : k) :
    zeroVar v (MvPolynomial.monomial m c) = if m v = 0 then MvPolynomial.monomial m c else 0 := by
  rw [zeroVar, MvPolynomial.aeval_monomial]
  split_ifs with hv
  · rw [MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
    congr 1
    apply Finset.prod_congr rfl
    intro u hu
    have huv : u ≠ v := by
      intro h
      subst h
      exact (Finsupp.mem_support_iff.mp hu) hv
    simp [huv]
  · have hmem : v ∈ m.support := Finsupp.mem_support_iff.mpr hv
    have hprod :
        (m.prod fun u e => (if u = v then (0 : MvPolynomial σ k) else MvPolynomial.X u) ^ e) = 0 := by
      rw [Finsupp.prod]
      apply Finset.prod_eq_zero hmem
      simp [zero_pow hv]
    rw [hprod, mul_zero]

private lemma coeff_zeroVar {σ : Type} [DecidableEq σ] {k : Type} [CommRing k]
    (v : σ) (p : MvPolynomial σ k) (d : σ →₀ ℕ) :
    MvPolynomial.coeff d (zeroVar v p) = if d v = 0 then MvPolynomial.coeff d p else 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ m ∈ p.support,
      MvPolynomial.coeff d (zeroVar v (MvPolynomial.monomial m (MvPolynomial.coeff m p))) =
        if m = d then (if d v = 0 then MvPolynomial.coeff d p else 0) else 0 := by
    intro m _
    rw [zeroVar_monomial]
    by_cases hmv : m v = 0
    · rw [if_pos hmv, MvPolynomial.coeff_monomial]
      by_cases hmd : m = d
      · subst hmd
        rw [if_pos rfl, if_pos rfl, if_pos hmv]
      · rw [if_neg hmd, if_neg hmd]
    · rw [if_neg hmv, MvPolynomial.coeff_zero]
      by_cases hmd : m = d
      · subst hmd
        rw [if_pos rfl, if_neg hmv]
      · rw [if_neg hmd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hd : d ∈ p.support
  · rw [if_pos hd]
  · rw [if_neg hd, MvPolynomial.notMem_support_iff.mp hd, ite_self]

private lemma zeroVar_zeroVar {σ : Type} [DecidableEq σ] {k : Type} [CommRing k]
    (v : σ) (p : MvPolynomial σ k) :
    zeroVar v (zeroVar v p) = zeroVar v p := by
  ext d
  rw [coeff_zeroVar, coeff_zeroVar]
  split_ifs <;> rfl

private lemma mem_vars_zeroVar {σ : Type} [DecidableEq σ] {k : Type} [CommRing k]
    (v : σ) (p : MvPolynomial σ k) {u : σ} (hu : u ∈ (zeroVar v p).vars) :
    u ∈ p.vars ∧ u ≠ v := by
  rw [MvPolynomial.mem_vars_iff_mem_support] at hu ⊢
  obtain ⟨d, hd, hud⟩ := hu
  have hcd : MvPolynomial.coeff d (zeroVar v p) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_zeroVar] at hcd
  by_cases hdv : d v = 0
  · rw [if_pos hdv] at hcd
    refine ⟨⟨d, MvPolynomial.mem_support_iff.mpr hcd, hud⟩, ?_⟩
    intro huv
    subst huv
    exact (Finsupp.mem_support_iff.mp hud) hdv
  · rw [if_neg hdv] at hcd
    exact (hcd rfl).elim

private noncomputable def divVar {σ : Type} [DecidableEq σ] {k : Type} [CommRing k]
    (v : σ) (p : MvPolynomial σ k) : MvPolynomial σ k :=
  ∑ m ∈ p.support,
    if m v = 0 then 0
    else MvPolynomial.monomial (m - Finsupp.single v 1) (MvPolynomial.coeff m p)

private lemma divVar_zero {σ : Type} [DecidableEq σ] {k : Type} [CommRing k] (v : σ) :
    divVar v (0 : MvPolynomial σ k) = 0 := by
  simp [divVar]

private lemma coeff_divVar {σ : Type} [DecidableEq σ] {k : Type} [CommRing k]
    (v : σ) (p : MvPolynomial σ k) (d : σ →₀ ℕ) :
    MvPolynomial.coeff d (divVar v p) = MvPolynomial.coeff (d + Finsupp.single v 1) p := by
  rw [divVar, MvPolynomial.coeff_sum]
  have hterm : ∀ m ∈ p.support,
      MvPolynomial.coeff d
        (if m v = 0 then 0
          else MvPolynomial.monomial (m - Finsupp.single v 1) (MvPolynomial.coeff m p)) =
        if m = d + Finsupp.single v 1 then MvPolynomial.coeff (d + Finsupp.single v 1) p else 0 := by
    intro m _
    by_cases hmv : m v = 0
    · rw [if_pos hmv, MvPolynomial.coeff_zero, if_neg]
      intro h
      have hv := congrArg (fun f : σ →₀ ℕ => f v) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hmv] at hv
      omega
    · rw [if_neg hmv, MvPolynomial.coeff_monomial]
      have hiff : m - Finsupp.single v 1 = d ↔ m = d + Finsupp.single v 1 := by
        constructor
        · intro h
          ext u
          have hu := congrArg (fun f : σ →₀ ℕ => f u) h
          by_cases huv : u = v
          · subst huv
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.add_apply] at hu ⊢
            omega
          · simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm huv),
              Finsupp.add_apply, Nat.sub_zero, add_zero] at hu ⊢
            exact hu
        · intro h
          subst h
          ext u
          by_cases huv : u = v
          · subst huv
            simp
          · simp [Finsupp.single_apply, Ne.symm huv]
      by_cases h : m = d + Finsupp.single v 1
      · rw [if_pos (hiff.mpr h), if_pos h, h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hd).symm

private lemma zeroVar_add_X_mul_divVar {σ : Type} [DecidableEq σ] {k : Type} [CommRing k]
    (v : σ) (p : MvPolynomial σ k) :
    zeroVar v p + MvPolynomial.X v * divVar v p = p := by
  ext d
  rw [MvPolynomial.coeff_add, coeff_zeroVar, MvPolynomial.coeff_X_mul']
  by_cases hdv : d v = 0
  · have hv : v ∉ d.support := by simp [Finsupp.mem_support_iff, hdv]
    rw [if_pos hdv, if_neg hv, add_zero]
  · have hv : v ∈ d.support := Finsupp.mem_support_iff.mpr hdv
    rw [if_neg hdv, if_pos hv, zero_add, coeff_divVar]
    congr 1
    ext u
    by_cases huv : u = v
    · subst huv
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_apply, Ne.symm huv]

/-! ### Part 3: Exactness of the polynomial Koszul complex on `MvPolynomial (ℕ ⊕ ℕ) k` -/

private abbrev Poly2 (k : Type) [Field k] : Type := MvPolynomial (ℕ ⊕ ℕ) k

private noncomputable def Yvar (k : Type) [Field k] (i : ℕ) : Poly2 k :=
  MvPolynomial.X (Sum.inr i)

private noncomputable def evB (k : Type) [Field k] : Poly2 k →ₐ[k] MvPolynomial ℕ k :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => 0))

private lemma evB_zeroVar_inr (k : Type) [Field k] (m : ℕ) (p : Poly2 k) :
    evB k (zeroVar (Sum.inr m) p) = evB k p := by
  have hcomp : (evB k).comp (zeroVar (Sum.inr m)) = evB k := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | inl i => simp [evB, zeroVar]
    | inr j =>
      by_cases h : j = m
      · subst h
        simp [evB, zeroVar]
      · simp [evB, zeroVar, h]
  exact AlgHom.congr_fun hcomp p

private lemma eq_zero_of_no_inr_vars (k : Type) [Field k] (p : Poly2 k)
    (hno : ∀ j, Sum.inr j ∉ p.vars) (hev : evB k p = 0) : p = 0 := by
  have hren :
      ((MvPolynomial.rename Sum.inl).toRingHom.comp (evB k).toRingHom) p =
        RingHom.id (Poly2 k) p := by
    refine MvPolynomial.hom_congr_vars ?_ ?_ rfl
    · ext c
      simp [evB, MvPolynomial.algebraMap_eq]
    · intro v hv _
      cases v with
      | inl i => simp [evB]
      | inr j => exact (hno j hv).elim
  have hren' : MvPolynomial.rename Sum.inl (evB k p) = p := hren
  rw [← hren', hev, map_zero]

private lemma poly_koszul_exact_zero (k : Type) [Field k] :
    ∀ (m : ℕ) (p : Poly2 k),
      (∀ j, Sum.inr j ∈ p.vars → j < m) →
      evB k p = 0 →
      ∃ u : Idx 1 →₀ Poly2 k, koszulDiff (Yvar k) 0 u ⟨∅, rfl⟩ = p
  | 0, p, hvars, hev => by
    have hp : p = 0 := eq_zero_of_no_inr_vars k p (fun j hj => by have := hvars j hj; omega) hev
    refine ⟨0, ?_⟩
    simp [hp]
  | m + 1, p, hvars, hev => by
    let p₀ : Poly2 k := zeroVar (Sum.inr m) p
    let q : Poly2 k := divVar (Sum.inr m) p
    have hvars₀ : ∀ j, Sum.inr j ∈ p₀.vars → j < m := by
      intro j hj
      obtain ⟨hjp, hjne⟩ := mem_vars_zeroVar (Sum.inr m) p hj
      have hlt : j < m + 1 := hvars j hjp
      have hne : j ≠ m := fun h => hjne (congrArg Sum.inr h)
      omega
    have hev₀ : evB k p₀ = 0 := by
      rw [evB_zeroVar_inr, hev]
    obtain ⟨u₀, hu₀⟩ := poly_koszul_exact_zero k m p₀ hvars₀ hev₀
    let sₘ : Idx 1 := ⟨{m}, Finset.card_singleton m⟩
    refine ⟨u₀ + Finsupp.single sₘ q, ?_⟩
    rw [map_add, Finsupp.add_apply, hu₀, koszulDiff_single]
    have hbasis : koszulDiffBasis (Yvar k) sₘ = Finsupp.single ⟨∅, rfl⟩ (Yvar k m) := by
      unfold koszulDiffBasis
      change ∑ i ∈ ({m} : Finset ℕ), _ = _
      rw [Finset.sum_singleton, dif_pos (Finset.mem_singleton_self m)]
      have hr : rankIn ({m} : Finset ℕ) m = 0 := by simp [rankIn]
      have he : (⟨({m} : Finset ℕ).erase m, by simp⟩ : Idx 0) = ⟨∅, rfl⟩ := by
        apply Subtype.ext
        simp
      rw [hr, pow_zero, one_mul]
      exact congrArg (fun x : Idx 0 => Finsupp.single x (Yvar k m)) he
    rw [hbasis, Finsupp.smul_single, smul_eq_mul, Finsupp.single_eq_same, mul_comm q (Yvar k m)]
    exact zeroVar_add_X_mul_divVar (Sum.inr m) p

private noncomputable def liftTop {A : Type} [CommRing A] (m n : ℕ) :
    (Idx n →₀ A) →ₗ[A] (Idx (n + 1) →₀ A) :=
  Finsupp.lsum A fun s =>
    if h : m ∉ s.1 then
      Finsupp.lsingle ⟨insert m s.1, by rw [Finset.card_insert_of_notMem h, s.2]⟩
    else 0

private lemma liftTop_single_of_notMem {A : Type} [CommRing A] (m n : ℕ)
    (s : Idx n) (hm : m ∉ s.1) (r : A) :
    liftTop m n (Finsupp.single s r) =
      Finsupp.single ⟨insert m s.1, by rw [Finset.card_insert_of_notMem hm, s.2]⟩ r := by
  rw [liftTop, Finsupp.lsum_single, dif_pos hm]
  rfl

private lemma liftTop_apply_of_notMem {A : Type} [CommRing A] (m n : ℕ)
    (c : Idx n →₀ A) (t : Idx (n + 1)) (hm : m ∉ t.1) :
    liftTop m n c t = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s r =>
    by_cases hms : m ∉ s.1
    · rw [liftTop_single_of_notMem m n s hms r, Finsupp.single_apply, if_neg]
      intro h
      have h1 : insert m s.1 = t.1 := congrArg Subtype.val h
      exact hm (h1 ▸ Finset.mem_insert_self m s.1)
    · rw [liftTop, Finsupp.lsum_single, dif_neg hms]
      simp

private lemma liftTop_apply_of_mem {A : Type} [CommRing A] (m n : ℕ)
    (c : Idx n →₀ A) (hc : ∀ s ∈ c.support, m ∉ s.1)
    (t : Idx (n + 1)) (hm : m ∈ t.1) :
    liftTop m n c t =
      c ⟨t.1.erase m, by rw [Finset.card_erase_of_mem hm, t.2]; exact Nat.add_sub_cancel n 1⟩ := by
  let t' : Idx n := ⟨t.1.erase m, by rw [Finset.card_erase_of_mem hm, t.2]; exact Nat.add_sub_cancel n 1⟩
  have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    simpa [Finsupp.sum] using (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  rw [map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ s ∈ c.support,
      liftTop m n (Finsupp.single s (c s)) t = if s = t' then c t' else 0 := by
    intro s hs
    have hms : m ∉ s.1 := hc s hs
    rw [liftTop_single_of_notMem m n s hms (c s), Finsupp.single_apply]
    have hiff :
        (⟨insert m s.1, by rw [Finset.card_insert_of_notMem hms, s.2]⟩ : Idx (n + 1)) = t ↔
          s = t' := by
      constructor
      · intro h
        apply Subtype.ext
        have h1 : insert m s.1 = t.1 := congrArg Subtype.val h
        calc
          s.1 = (insert m s.1).erase m := (Finset.erase_insert hms).symm
          _ = t.1.erase m := by rw [h1]
      · intro h
        apply Subtype.ext
        have h1 : s.1 = t.1.erase m := congrArg Subtype.val h
        change insert m s.1 = t.1
        rw [h1, Finset.insert_erase hm]
    by_cases hst : s = t'
    · rw [if_pos (hiff.mpr hst), if_pos hst, hst]
    · rw [if_neg (fun h => hst (hiff.mp h)), if_neg hst]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with ht'
  · rfl
  · exact (Finsupp.notMem_support_iff.mp ht').symm

private lemma koszulDiff_liftTop_succ {A : Type} [CommRing A] (a : ℕ → A) (m n : ℕ)
    (c : Idx (n + 1) →₀ A) (hc : ∀ s ∈ c.support, ∀ i ∈ s.1, i < m) :
    koszulDiff a (n + 1) (liftTop m (n + 1) c) =
      ((-1 : A) ^ (n + 1) * a m) • c + liftTop m n (koszulDiff a n c) := by
  have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    simpa [Finsupp.sum] using (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hlt : ∀ i ∈ s.1, i < m := hc s hs
  have hms : m ∉ s.1 := fun hm => Nat.lt_irrefl m (hlt m hm)
  rw [liftTop_single_of_notMem m (n + 1) s hms (c s), koszulDiff_single, koszulDiff_single,
    map_smul, Finsupp.smul_single, smul_eq_mul]
  unfold koszulDiffBasis
  dsimp only
  rw [Finset.sum_insert hms, dif_pos (Finset.mem_insert_self m s.1), smul_add,
    Finsupp.smul_single, smul_eq_mul, Finset.smul_sum, map_sum, Finset.smul_sum]
  congr 1
  · have he :
        (⟨(insert m s.1).erase m, by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self m s.1),
            Finset.card_insert_of_notMem hms, s.2]
          exact Nat.add_sub_cancel (n + 1) 1⟩ : Idx (n + 1)) = s := by
      apply Subtype.ext
      exact Finset.erase_insert hms
    have hr : rankIn (insert m s.1) m = n + 1 := by
      unfold rankIn
      have hf : (insert m s.1).filter (· < m) = s.1 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxm⟩
          · exact (Nat.lt_irrefl _ hxm).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, hlt x hx⟩
      rw [hf, s.2]
    rw [he, hr, mul_comm (c s) _]
  · apply Finset.sum_congr rfl
    intro b hb
    have hbm : b < m := hlt b hb
    have hbne : b ≠ m := ne_of_lt hbm
    have hb_ins : b ∈ insert m s.1 := Finset.mem_insert_of_mem hb
    have hm_erase : m ∉ s.1.erase b := fun hm => hms (Finset.mem_of_mem_erase hm)
    rw [dif_pos hb_ins, dif_pos hb, Finsupp.smul_single, smul_eq_mul,
      liftTop_single_of_notMem m n _ hm_erase, Finsupp.smul_single, smul_eq_mul]
    have hset :
        (⟨(insert m s.1).erase b, by
          rw [Finset.card_erase_of_mem hb_ins, Finset.card_insert_of_notMem hms, s.2]
          exact Nat.add_sub_cancel (n + 1) 1⟩ : Idx (n + 1)) =
        ⟨insert m (s.1.erase b), by
          rw [Finset.card_insert_of_notMem hm_erase, Finset.card_erase_of_mem hb, s.2]
          exact Nat.sub_add_cancel (Nat.succ_pos n)⟩ := by
      apply Subtype.ext
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxb, rfl | hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxb, hx⟩
      · rintro (rfl | ⟨hxb, hx⟩)
        · exact ⟨hbne.symm, Or.inl rfl⟩
        · exact ⟨hxb, Or.inr hx⟩
    have hr : rankIn (insert m s.1) b = rankIn s.1 b := by
      unfold rankIn
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxb⟩
        · exact (Nat.not_lt_of_gt hbm hxb).elim
        · exact ⟨hx, hxb⟩
      · rintro ⟨hx, hxb⟩
        exact ⟨Or.inr hx, hxb⟩
    rw [hset, hr]

private lemma koszulDiff_liftTop_apply_of_notMem {A : Type} [CommRing A] (a : ℕ → A) (m n : ℕ)
    (c : Idx n →₀ A) (hc : ∀ s ∈ c.support, ∀ i ∈ s.1, i < m)
    (t : Idx n) (hmt : m ∉ t.1) :
    koszulDiff a n (liftTop m n c) t = (-1 : A) ^ n * a m * c t := by
  have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    simpa [Finsupp.sum] using (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ s ∈ c.support,
      koszulDiff a n (liftTop m n (Finsupp.single s (c s))) t =
        if s = t then (-1 : A) ^ n * a m * c t else 0 := by
    intro s hs
    have hlt : ∀ i ∈ s.1, i < m := hc s hs
    have hms : m ∉ s.1 := fun hm => Nat.lt_irrefl m (hlt m hm)
    rw [liftTop_single_of_notMem m n s hms (c s), koszulDiff_single]
    unfold koszulDiffBasis
    dsimp only
    rw [Finset.sum_insert hms, dif_pos (Finset.mem_insert_self m s.1), smul_add,
      Finsupp.add_apply, Finsupp.smul_single, smul_eq_mul, Finset.smul_sum, Finsupp.finsetSum_apply]
    have hrest :
        (∑ b ∈ s.1,
          ((c s) • if h : b ∈ insert m s.1 then
            Finsupp.single
              ⟨(insert m s.1).erase b, by
                rw [Finset.card_erase_of_mem h, Finset.card_insert_of_notMem hms, s.2]
                exact Nat.add_sub_cancel n 1⟩
              ((-1 : A) ^ rankIn (insert m s.1) b * a b)
          else 0) t) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have hb_ins : b ∈ insert m s.1 := Finset.mem_insert_of_mem hb
      have hbm : b ≠ m := ne_of_lt (hlt b hb)
      rw [dif_pos hb_ins, Finsupp.smul_single, Finsupp.single_apply, if_neg]
      intro h
      have h1 : (insert m s.1).erase b = t.1 := congrArg Subtype.val h
      have hmin : m ∈ (insert m s.1).erase b :=
        Finset.mem_erase.mpr ⟨hbm.symm, Finset.mem_insert_self m s.1⟩
      exact hmt (h1 ▸ hmin)
    rw [hrest, add_zero]
    have he :
        (⟨(insert m s.1).erase m, by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self m s.1),
            Finset.card_insert_of_notMem hms, s.2]
          exact Nat.add_sub_cancel n 1⟩ : Idx n) = s := by
      apply Subtype.ext
      exact Finset.erase_insert hms
    have hr : rankIn (insert m s.1) m = n := by
      unfold rankIn
      have hf : (insert m s.1).filter (· < m) = s.1 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxm⟩
          · exact (Nat.lt_irrefl _ hxm).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, hlt x hx⟩
      rw [hf, s.2]
    rw [he, hr, Finsupp.single_apply]
    by_cases hst : s = t
    · subst hst
      rw [if_pos rfl, if_pos rfl, mul_comm]
    · rw [if_neg hst, if_neg hst]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with ht
  · rfl
  · rw [Finsupp.notMem_support_iff.mp ht, mul_zero]

private lemma koszulDiff_support_lt {A : Type} [CommRing A] (a : ℕ → A) (m n : ℕ)
    (c : Idx (n + 1) →₀ A) (hc : ∀ s ∈ c.support, ∀ i ∈ s.1, i < m) :
    ∀ t ∈ (koszulDiff a n c).support, ∀ i ∈ t.1, i < m := by
  intro t ht
  by_contra hnot
  push_neg at hnot
  obtain ⟨i₀, hi₀t, hge⟩ := hnot
  apply (Finsupp.mem_support_iff.mp ht)
  have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    simpa [Finsupp.sum] using (Finsupp.sum_single c).symm
  rw [hsum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [koszulDiff_single]
  unfold koszulDiffBasis
  rw [Finset.smul_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro b hb
  rw [dif_pos hb, Finsupp.smul_single, Finsupp.single_apply, if_neg]
  intro h
  have h1 : s.1.erase b = t.1 := congrArg Subtype.val h
  have hi₀s : i₀ ∈ s.1 := Finset.mem_of_mem_erase (h1.symm ▸ hi₀t)
  exact Nat.not_lt_of_ge hge (hc s hs i₀ hi₀s)

private lemma zeroVar_koszulDiff_of_lt (k : Type) [Field k] (m n : ℕ)
    (c : Idx (n + 1) →₀ Poly2 k)
    (hc_idx : ∀ s ∈ c.support, ∀ i ∈ s.1, i < m)
    (hc_fix : ∀ s, zeroVar (Sum.inr m) (c s) = c s) :
    ∀ t : Idx n,
      zeroVar (Sum.inr m) (koszulDiff (Yvar k) n c t) = koszulDiff (Yvar k) n c t := by
  intro t
  have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    simpa [Finsupp.sum] using (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro s hs
  rw [koszulDiff_single]
  unfold koszulDiffBasis
  simp only [Finset.smul_sum, Finsupp.finsetSum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [dif_pos hb, Finsupp.smul_single, smul_eq_mul, Finsupp.single_apply]
  split_ifs with hst
  · have hbm : b ≠ m := ne_of_lt (hc_idx s hs b hb)
    simp only [map_mul, map_pow, map_neg, map_one, hc_fix s]
    have hY : zeroVar (Sum.inr m) (Yvar k b) = Yvar k b := by
      simp [zeroVar, Yvar, hbm]
    rw [hY]
  · simp

private lemma poly_koszul_exact_pos (k : Type) [Field k] :
    ∀ (m n : ℕ) (w : Idx (n + 1) →₀ Poly2 k),
      (∀ s ∈ w.support, ∀ i ∈ s.1, i < m) →
      (∀ s ∈ w.support, ∀ j, Sum.inr j ∈ (w s).vars → j < m) →
      koszulDiff (Yvar k) n w = 0 →
      ∃ u : Idx (n + 2) →₀ Poly2 k, koszulDiff (Yvar k) (n + 1) u = w
  | 0, n, w, hidx, _, _ => by
    have hw : w = 0 := by
      apply Finsupp.ext
      intro s
      by_contra hne
      have hs : s ∈ w.support := Finsupp.mem_support_iff.mpr hne
      have hne_s : s.1.Nonempty := Finset.card_pos.mp (by rw [s.2]; exact Nat.succ_pos n)
      obtain ⟨i, hi⟩ := hne_s
      have := hidx s hs i hi
      omega
    refine ⟨0, ?_⟩
    simp [hw]
  | m + 1, n, w, hidx, hvars, hdw => by
    let w₁ : Idx (n + 1) →₀ Poly2 k :=
      ∑ s ∈ w.support, if m ∉ s.1 then Finsupp.single s (w s) else 0
    let w₂ : Idx n →₀ Poly2 k :=
      ∑ s ∈ w.support,
        if h : m ∈ s.1 then
          Finsupp.single
            ⟨s.1.erase m, by rw [Finset.card_erase_of_mem h, s.2]; exact Nat.add_sub_cancel n 1⟩
            (w s)
        else 0
    have hw₁_apply : ∀ t : Idx (n + 1), w₁ t = if m ∉ t.1 then w t else 0 := by
      intro t
      dsimp only [w₁]
      rw [Finsupp.finsetSum_apply]
      have hterm : ∀ s ∈ w.support,
          (if m ∉ s.1 then Finsupp.single s (w s) else (0 : Idx (n + 1) →₀ Poly2 k)) t =
            if s = t then (if m ∉ t.1 then w t else 0) else 0 := by
        intro s _
        by_cases hms : m ∉ s.1
        · rw [if_pos hms, Finsupp.single_apply]
          by_cases hst : s = t
          · subst hst; rw [if_pos rfl, if_pos rfl, if_pos hms]
          · rw [if_neg hst, if_neg hst]
        · rw [if_neg hms, Finsupp.zero_apply]
          by_cases hst : s = t
          · subst hst; rw [if_pos rfl, if_neg hms]
          · rw [if_neg hst]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases ht : t ∈ w.support
      · rw [if_pos ht]
      · rw [if_neg ht, Finsupp.notMem_support_iff.mp ht, ite_self]
    have hw₁_idx : ∀ s ∈ w₁.support, ∀ i ∈ s.1, i < m := by
      intro s hs i hi
      have hne : w₁ s ≠ 0 := Finsupp.mem_support_iff.mp hs
      rw [hw₁_apply] at hne
      by_cases hms : m ∉ s.1
      · rw [if_pos hms] at hne
        have hlt : i < m + 1 := hidx s (Finsupp.mem_support_iff.mpr hne) i hi
        have him : i ≠ m := fun h => hms (h ▸ hi)
        omega
      · rw [if_neg hms] at hne
        exact (hne rfl).elim
    have hw₂_idx : ∀ s' ∈ w₂.support, ∀ i ∈ s'.1, i < m := by
      intro s' hs'
      by_contra hnot
      push_neg at hnot
      obtain ⟨i₀, hi₀, hge⟩ := hnot
      apply (Finsupp.mem_support_iff.mp hs')
      dsimp only [w₂]
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro s hs
      by_cases hms : m ∈ s.1
      · rw [dif_pos hms, Finsupp.single_apply, if_neg]
        intro h
        have h1 : s.1.erase m = s'.1 := congrArg Subtype.val h
        have hi₀' : i₀ ≠ m ∧ i₀ ∈ s.1 := Finset.mem_erase.mp (h1.symm ▸ hi₀)
        have hlt : i₀ < m + 1 := hidx s hs i₀ hi₀'.2
        omega
      · rw [dif_neg hms, Finsupp.zero_apply]
    have hw_split : w = w₁ + liftTop m n w₂ := by
      apply Finsupp.ext
      intro t
      rw [Finsupp.add_apply, hw₁_apply]
      by_cases hmt : m ∈ t.1
      · rw [if_neg (not_not.mpr hmt), zero_add,
          liftTop_apply_of_mem m n w₂ (fun s' hs' hm' => Nat.lt_irrefl m (hw₂_idx s' hs' m hm')) t hmt]
        dsimp only [w₂]
        rw [Finsupp.finsetSum_apply]
        let t' : Idx n := ⟨t.1.erase m, by rw [Finset.card_erase_of_mem hmt, t.2]; exact Nat.add_sub_cancel n 1⟩
        have hterm : ∀ s ∈ w.support,
            (if h : m ∈ s.1 then
              Finsupp.single
                ⟨s.1.erase m, by rw [Finset.card_erase_of_mem h, s.2]; exact Nat.add_sub_cancel n 1⟩
                (w s)
            else (0 : Idx n →₀ Poly2 k)) t' = if s = t then w t else 0 := by
          intro s _
          by_cases hms : m ∈ s.1
          · rw [dif_pos hms, Finsupp.single_apply]
            have hiff :
                (⟨s.1.erase m, by rw [Finset.card_erase_of_mem hms, s.2]; exact Nat.add_sub_cancel n 1⟩ : Idx n) = t' ↔
                  s = t := by
              constructor
              · intro h
                apply Subtype.ext
                have h1 : s.1.erase m = t.1.erase m := congrArg Subtype.val h
                calc
                  s.1 = insert m (s.1.erase m) := (Finset.insert_erase hms).symm
                  _ = insert m (t.1.erase m) := by rw [h1]
                  _ = t.1 := Finset.insert_erase hmt
              · intro h
                subst h
                rfl
            by_cases hst : s = t
            · subst hst; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg (fun h => hst (hiff.mp h)), if_neg hst]
          · rw [dif_neg hms, Finsupp.zero_apply]
            by_cases hst : s = t
            · subst hst; exact (hms hmt).elim
            · rw [if_neg hst]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with ht
        · rfl
        · exact Finsupp.notMem_support_iff.mp ht
      · rw [if_pos hmt, liftTop_apply_of_notMem m n w₂ t hmt, add_zero]
    let w₁₀ : Idx (n + 1) →₀ Poly2 k :=
      Finsupp.mapRange (zeroVar (Sum.inr m)) (map_zero _) w₁
    let q₁ : Idx (n + 1) →₀ Poly2 k :=
      Finsupp.mapRange (divVar (Sum.inr m)) (divVar_zero _) w₁
    have hw₁_decomp : w₁ = w₁₀ + (Yvar k m) • q₁ := by
      apply Finsupp.ext
      intro s
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, w₁₀, q₁,
        Finsupp.mapRange_apply, Yvar]
      exact (zeroVar_add_X_mul_divVar (Sum.inr m) (w₁ s)).symm
    have hw₁₀_idx : ∀ s ∈ w₁₀.support, ∀ i ∈ s.1, i < m := by
      intro s hs
      have hs1 : s ∈ w₁.support := Finsupp.support_mapRange hs
      exact hw₁_idx s hs1
    have hq₁_idx : ∀ s ∈ q₁.support, ∀ i ∈ s.1, i < m := by
      intro s hs
      have hs1 : s ∈ w₁.support := Finsupp.support_mapRange hs
      exact hw₁_idx s hs1
    have hw₁₀_vars : ∀ s ∈ w₁₀.support, ∀ j, Sum.inr j ∈ (w₁₀ s).vars → j < m := by
      intro s hs j hj
      have hs1 : s ∈ w₁.support := Finsupp.support_mapRange hs
      have hne1 : w₁ s ≠ 0 := Finsupp.mem_support_iff.mp hs1
      rw [hw₁_apply] at hne1
      have hms : m ∉ s.1 := by
        intro hc
        rw [if_neg (not_not.mpr hc)] at hne1
        exact hne1 rfl
      have hw₁s : w₁ s = w s := by rw [hw₁_apply, if_pos hms]
      have hsw : s ∈ w.support := Finsupp.mem_support_iff.mpr (by rw [if_pos hms] at hne1; exact hne1)
      have hj' : Sum.inr j ∈ (zeroVar (Sum.inr m) (w s)).vars := by
        simpa [w₁₀, Finsupp.mapRange_apply, hw₁s] using hj
      obtain ⟨hjw, hjne⟩ := mem_vars_zeroVar (Sum.inr m) (w s) hj'
      have hlt : j < m + 1 := hvars s hsw j hjw
      have hne : j ≠ m := fun h => hjne (congrArg Sum.inr h)
      omega
    let signN : Poly2 k := (-1 : Poly2 k) ^ (n + 1)
    have hsign_sq : signN * signN = 1 := by
      dsimp only [signN]
      rw [← mul_pow]
      norm_num
    let u₁ : Idx (n + 2) →₀ Poly2 k := signN • liftTop m (n + 1) q₁
    let w₂' : Idx n →₀ Poly2 k := w₂ - signN • koszulDiff (Yvar k) n q₁
    have hdu₁ : koszulDiff (Yvar k) (n + 1) u₁ =
        (Yvar k m) • q₁ + liftTop m n (signN • koszulDiff (Yvar k) n q₁) := by
      dsimp only [u₁]
      rw [map_smul, koszulDiff_liftTop_succ (Yvar k) m n q₁ hq₁_idx, smul_add, smul_smul]
      have hmul : signN * ((-1 : Poly2 k) ^ (n + 1) * Yvar k m) = Yvar k m := by
        calc
          signN * ((-1 : Poly2 k) ^ (n + 1) * Yvar k m)
            = (signN * signN) * Yvar k m := by dsimp only [signN]; ring
          _ = 1 * Yvar k m := by rw [hsign_sq]
          _ = Yvar k m := one_mul _
      rw [hmul, map_smul]
    have hw_sub : w - koszulDiff (Yvar k) (n + 1) u₁ = w₁₀ + liftTop m n w₂' := by
      rw [hw_split, hw₁_decomp, hdu₁]
      dsimp only [w₂']
      rw [map_sub]
      abel
    have hdw_sub : koszulDiff (Yvar k) n (w₁₀ + liftTop m n w₂') = 0 := by
      rw [← hw_sub, map_sub, hdw, koszulDiff_comp_koszulDiff, sub_self]
    have hw₂'_idx : ∀ s' ∈ w₂'.support, ∀ i ∈ s'.1, i < m := by
      intro s' hs'
      by_cases h1 : s' ∈ w₂.support
      · exact hw₂_idx s' h1
      · have h2 : s' ∈ (signN • koszulDiff (Yvar k) n q₁).support := by
          rw [Finsupp.mem_support_iff]
          intro h0
          apply Finsupp.mem_support_iff.mp hs'
          dsimp only [w₂']
          rw [Finsupp.sub_apply, Finsupp.notMem_support_iff.mp h1, h0, sub_zero]
        exact koszulDiff_support_lt (Yvar k) m n q₁ hq₁_idx s' (Finsupp.support_smul h2)
    have hdw₁₀ : koszulDiff (Yvar k) n w₁₀ = 0 := by
      apply Finsupp.ext
      intro t
      by_cases hmt : m ∉ t.1
      · have h0 : (koszulDiff (Yvar k) n (w₁₀ + liftTop m n w₂')) t = 0 := by
          rw [hdw_sub]; rfl
        rw [map_add, Finsupp.add_apply,
          koszulDiff_liftTop_apply_of_notMem (Yvar k) m n w₂' hw₂'_idx t hmt] at h0
        have hz := congrArg (zeroVar (Sum.inr m)) h0
        rw [map_add, map_zero, map_mul, map_mul] at hz
        have hY0 : zeroVar (Sum.inr m) (Yvar k m) = 0 := by simp [zeroVar, Yvar]
        rw [hY0, mul_zero, zero_mul, add_zero] at hz
        have hfix : zeroVar (Sum.inr m) (koszulDiff (Yvar k) n w₁₀ t) =
            koszulDiff (Yvar k) n w₁₀ t :=
          zeroVar_koszulDiff_of_lt k m n w₁₀ hw₁₀_idx
            (fun s => by simp [w₁₀, Finsupp.mapRange_apply, zeroVar_zeroVar]) t
        rw [hfix] at hz
        exact hz
      · push_neg at hmt
        by_contra hne
        have hlt := koszulDiff_support_lt (Yvar k) m n w₁₀ hw₁₀_idx t
          (Finsupp.mem_support_iff.mpr hne) m hmt
        exact Nat.lt_irrefl m hlt
    have hw₂'_zero : w₂' = 0 := by
      apply Finsupp.ext
      intro t
      by_cases hmt : m ∉ t.1
      · have h0 : (koszulDiff (Yvar k) n (w₁₀ + liftTop m n w₂')) t = 0 := by
          rw [hdw_sub]; rfl
        rw [map_add, Finsupp.add_apply, hdw₁₀, Finsupp.zero_apply, zero_add,
          koszulDiff_liftTop_apply_of_notMem (Yvar k) m n w₂' hw₂'_idx t hmt] at h0
        have hmul0 : Yvar k m * w₂' t = 0 := by
          have h1 := congrArg (fun x : Poly2 k => (-1 : Poly2 k) ^ n * x) h0
          rw [mul_zero] at h1
          have hsq : (-1 : Poly2 k) ^ n * (-1 : Poly2 k) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          calc
            Yvar k m * w₂' t = 1 * (Yvar k m * w₂' t) := (one_mul _).symm
            _ = ((-1 : Poly2 k) ^ n * (-1 : Poly2 k) ^ n) * (Yvar k m * w₂' t) := by rw [hsq]
            _ = (-1 : Poly2 k) ^ n * ((-1 : Poly2 k) ^ n * Yvar k m * w₂' t) := by ring
            _ = 0 := h1
        have hYne : Yvar k m ≠ 0 := MvPolynomial.X_ne_zero (Sum.inr m)
        exact (mul_eq_zero.mp hmul0).resolve_left hYne
      · push_neg at hmt
        by_contra hne
        exact Nat.lt_irrefl m (hw₂'_idx t (Finsupp.mem_support_iff.mpr hne) m hmt)
    obtain ⟨u₀, hu₀⟩ := poly_koszul_exact_pos k m n w₁₀ hw₁₀_idx hw₁₀_vars hdw₁₀
    refine ⟨u₀ + u₁, ?_⟩
    rw [map_add, hu₀]
    have hw_eq : w - koszulDiff (Yvar k) (n + 1) u₁ = w₁₀ := by
      rw [hw_sub, hw₂'_zero, map_zero, add_zero]
    rw [← hw_eq, sub_add_cancel]

/-! ### Part 4: Embedding `MvPolynomial (ℕ ⊕ ℕ) k ↪ F ⊗[k] F` and clearing denominators -/

private abbrev Poly1 (k : Type) [Field k] : Type := MvPolynomial ℕ k

private abbrev EnvAlg (k : Type) [Field k] : Type :=
  TensorProduct k (FuncField k) (FuncField k)

private noncomputable def xVar (k : Type) [Field k] (i : ℕ) : FuncField k :=
  algebraMap (Poly1 k) (FuncField k) (MvPolynomial.X i)

private noncomputable def tElem (k : Type) [Field k] (i : ℕ) : EnvAlg k :=
  TensorProduct.tmul k (xVar k i) 1 - TensorProduct.tmul k 1 (xVar k i)

private noncomputable def shearHom (k : Type) [Field k] : Poly2 k →ₐ[k] Poly2 k :=
  MvPolynomial.aeval
    (Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
      (fun i => MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)))

private lemma shearHom_comp_self (k : Type) [Field k] :
    (shearHom k).comp (shearHom k) = AlgHom.id k (Poly2 k) := by
  apply MvPolynomial.algHom_ext
  intro v
  cases v with
  | inl i => simp [shearHom]
  | inr i => simp [shearHom]

private lemma shearHom_injective (k : Type) [Field k] : Function.Injective (shearHom k) := by
  intro a b h
  have h1 := congrArg (shearHom k) h
  have hcomp := shearHom_comp_self k
  have ha : shearHom k (shearHom k a) = a := AlgHom.congr_fun hcomp a
  have hb : shearHom k (shearHom k b) = b := AlgHom.congr_fun hcomp b
  rw [ha, hb] at h1
  exact h1

private noncomputable def embedPoly (k : Type) [Field k] : Poly2 k →ₐ[k] EnvAlg k :=
  let toF : Poly1 k →ₐ[k] FuncField k := IsScalarTower.toAlgHom k (Poly1 k) (FuncField k)
  let mapPP : TensorProduct k (Poly1 k) (Poly1 k) →ₐ[k] EnvAlg k :=
    Algebra.TensorProduct.map toF toF
  let eSum : TensorProduct k (Poly1 k) (Poly1 k) ≃ₐ[k] Poly2 k :=
    MvPolynomial.tensorEquivSum k ℕ ℕ k
  (mapPP.comp eSum.symm.toAlgHom).comp (shearHom k)

private lemma embedPoly_injective (k : Type) [Field k] : Function.Injective (embedPoly k) := by
  let toF : Poly1 k →ₐ[k] FuncField k := IsScalarTower.toAlgHom k (Poly1 k) (FuncField k)
  have htoF_inj : Function.Injective toF := IsFractionRing.injective (Poly1 k) (FuncField k)
  haveI : Module.Free k (Poly1 k) := Module.Free.of_divisionRing k (Poly1 k)
  haveI : Module.Free k (FuncField k) := Module.Free.of_divisionRing k (FuncField k)
  haveI : Module.Flat k (Poly1 k) := Module.Flat.of_free
  haveI : Module.Flat k (FuncField k) := Module.Flat.of_free
  have hmapL : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k (FuncField k)) toF) := by
    have heq : (Algebra.TensorProduct.map (AlgHom.id k (FuncField k)) toF : _ → _) =
        (toF.toLinearMap.lTensor (FuncField k) : _ → _) := by
      funext x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    rw [heq]
    exact Module.Flat.lTensor_preserves_injective_linearMap toF.toLinearMap htoF_inj
  have hmapR : Function.Injective (Algebra.TensorProduct.map toF (AlgHom.id k (Poly1 k))) := by
    have heq : (Algebra.TensorProduct.map toF (AlgHom.id k (Poly1 k)) : _ → _) =
        (toF.toLinearMap.rTensor (Poly1 k) : _ → _) := by
      funext x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    rw [heq]
    exact Module.Flat.rTensor_preserves_injective_linearMap toF.toLinearMap htoF_inj
  have hmapPP : Function.Injective (Algebra.TensorProduct.map toF toF) := by
    have hcomp : Algebra.TensorProduct.map toF toF =
        (Algebra.TensorProduct.map (AlgHom.id k (FuncField k)) toF).comp
          (Algebra.TensorProduct.map toF (AlgHom.id k (Poly1 k))) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
    rw [hcomp]
    exact hmapL.comp hmapR
  change Function.Injective
    (((Algebra.TensorProduct.map toF toF).comp
      (MvPolynomial.tensorEquivSum k ℕ ℕ k).symm.toAlgHom).comp (shearHom k))
  exact (hmapPP.comp (MvPolynomial.tensorEquivSum k ℕ ℕ k).symm.injective).comp
    (shearHom_injective k)

private lemma embedPoly_tmul (k : Type) [Field k] (p q : Poly1 k) :
    embedPoly k (shearHom k (MvPolynomial.tensorEquivSum k ℕ ℕ k (TensorProduct.tmul k p q))) =
      TensorProduct.tmul k (algebraMap (Poly1 k) (FuncField k) p)
        (algebraMap (Poly1 k) (FuncField k) q) := by
  dsimp only [embedPoly]
  have hss :
      shearHom k (shearHom k (MvPolynomial.tensorEquivSum k ℕ ℕ k (TensorProduct.tmul k p q))) =
        MvPolynomial.tensorEquivSum k ℕ ℕ k (TensorProduct.tmul k p q) :=
    AlgHom.congr_fun (shearHom_comp_self k) _
  change Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (Poly1 k) (FuncField k))
    (IsScalarTower.toAlgHom k (Poly1 k) (FuncField k))
    ((MvPolynomial.tensorEquivSum k ℕ ℕ k).symm (shearHom k (shearHom k _))) = _
  rw [hss, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul]
  rfl

private lemma embedPoly_X_inl (k : Type) [Field k] (i : ℕ) :
    embedPoly k (MvPolynomial.X (Sum.inl i)) = TensorProduct.tmul k (xVar k i) 1 := by
  dsimp only [embedPoly]
  have h1 : shearHom k (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X (Sum.inl i) := by
    simp [shearHom]
  have h2 : (MvPolynomial.tensorEquivSum k ℕ ℕ k).symm (MvPolynomial.X (Sum.inl i)) =
      TensorProduct.tmul k (MvPolynomial.X i) (1 : Poly1 k) := by
    apply (MvPolynomial.tensorEquivSum k ℕ ℕ k).injective
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.tensorEquivSum_X_tmul_one]
  change Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (Poly1 k) (FuncField k))
    (IsScalarTower.toAlgHom k (Poly1 k) (FuncField k))
    ((MvPolynomial.tensorEquivSum k ℕ ℕ k).symm (shearHom k (MvPolynomial.X (Sum.inl i)))) = _
  rw [h1, h2, Algebra.TensorProduct.map_tmul]
  simp [xVar]

private lemma embedPoly_Yvar (k : Type) [Field k] (i : ℕ) :
    embedPoly k (Yvar k i) = tElem k i := by
  dsimp only [embedPoly, Yvar]
  have h1 : shearHom k (MvPolynomial.X (Sum.inr i)) =
      MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i) := by
    simp [shearHom]
  have h2L : (MvPolynomial.tensorEquivSum k ℕ ℕ k).symm (MvPolynomial.X (Sum.inl i)) =
      TensorProduct.tmul k (MvPolynomial.X i) (1 : Poly1 k) := by
    apply (MvPolynomial.tensorEquivSum k ℕ ℕ k).injective
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.tensorEquivSum_X_tmul_one]
  have h2R : (MvPolynomial.tensorEquivSum k ℕ ℕ k).symm (MvPolynomial.X (Sum.inr i)) =
      TensorProduct.tmul k (1 : Poly1 k) (MvPolynomial.X i) := by
    apply (MvPolynomial.tensorEquivSum k ℕ ℕ k).injective
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.tensorEquivSum_one_tmul_X]
  change Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (Poly1 k) (FuncField k))
    (IsScalarTower.toAlgHom k (Poly1 k) (FuncField k))
    ((MvPolynomial.tensorEquivSum k ℕ ℕ k).symm (shearHom k (MvPolynomial.X (Sum.inr i)))) = _
  rw [h1, map_sub, h2L, h2R, map_sub, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul]
  simp [tElem, xVar]

private lemma lmul'_embedPoly (k : Type) [Field k] (p : Poly2 k) :
    Algebra.TensorProduct.lmul' k (S := FuncField k) (embedPoly k p) =
      algebraMap (Poly1 k) (FuncField k) (evB k p) := by
  have hcomp :
      (Algebra.TensorProduct.lmul' k (S := FuncField k)).comp (embedPoly k) =
        (IsScalarTower.toAlgHom k (Poly1 k) (FuncField k)).comp (evB k) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | inl i =>
      simp only [AlgHom.comp_apply, embedPoly_X_inl, Algebra.TensorProduct.lmul'_apply_tmul,
        mul_one, evB, MvPolynomial.aeval_X, Sum.elim_inl]
      rfl
    | inr i =>
      have hY : embedPoly k (MvPolynomial.X (Sum.inr i)) = tElem k i := embedPoly_Yvar k i
      simp only [AlgHom.comp_apply, hY, tElem, map_sub, Algebra.TensorProduct.lmul'_apply_tmul,
        mul_one, one_mul, sub_self, evB, MvPolynomial.aeval_X, Sum.elim_inr, map_zero]
  exact AlgHom.congr_fun hcomp p

private noncomputable def denomElem (k : Type) [Field k] (dL dR : Poly1 k) : EnvAlg k :=
  TensorProduct.tmul k (algebraMap (Poly1 k) (FuncField k) dL)
    (algebraMap (Poly1 k) (FuncField k) dR)

private noncomputable def denomPoly (k : Type) [Field k] (dL dR : Poly1 k) : Poly2 k :=
  shearHom k (MvPolynomial.tensorEquivSum k ℕ ℕ k (TensorProduct.tmul k dL dR))

private lemma embedPoly_denomPoly (k : Type) [Field k] (dL dR : Poly1 k) :
    embedPoly k (denomPoly k dL dR) = denomElem k dL dR :=
  embedPoly_tmul k dL dR

private lemma denomElem_mul (k : Type) [Field k] (dL₁ dR₁ dL₂ dR₂ : Poly1 k) :
    denomElem k (dL₁ * dL₂) (dR₁ * dR₂) = denomElem k dL₁ dR₁ * denomElem k dL₂ dR₂ := by
  simp only [denomElem, map_mul, Algebra.TensorProduct.tmul_mul_tmul]

private lemma denomElem_isUnit (k : Type) [Field k] {dL dR : Poly1 k}
    (hL : dL ≠ 0) (hR : dR ≠ 0) : IsUnit (denomElem k dL dR) := by
  have hL' : algebraMap (Poly1 k) (FuncField k) dL ≠ 0 := by
    intro h
    exact hL (IsFractionRing.injective (Poly1 k) (FuncField k) (by simpa using h))
  have hR' : algebraMap (Poly1 k) (FuncField k) dR ≠ 0 := by
    intro h
    exact hR (IsFractionRing.injective (Poly1 k) (FuncField k) (by simpa using h))
  refine ⟨⟨denomElem k dL dR,
    TensorProduct.tmul k (algebraMap (Poly1 k) (FuncField k) dL)⁻¹
      (algebraMap (Poly1 k) (FuncField k) dR)⁻¹, ?_, ?_⟩, rfl⟩
  · rw [denomElem, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hL',
      mul_inv_cancel₀ hR', ← Algebra.TensorProduct.one_def]
  · rw [denomElem, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hL',
      inv_mul_cancel₀ hR', ← Algebra.TensorProduct.one_def]

private lemma exists_clear_denom_elem (k : Type) [Field k] (r : EnvAlg k) :
    ∃ (dL dR : Poly1 k), dL ≠ 0 ∧ dR ≠ 0 ∧ ∃ b : Poly2 k,
      denomElem k dL dR * r = embedPoly k b := by
  induction r using TensorProduct.induction_on with
  | zero =>
    exact ⟨1, 1, one_ne_zero, one_ne_zero, 0, by simp⟩
  | tmul f g =>
    obtain ⟨pL, dL, hdL, hf⟩ := IsFractionRing.div_surjective (Poly1 k) f
    obtain ⟨pR, dR, hdR, hg⟩ := IsFractionRing.div_surjective (Poly1 k) g
    have hdL0 : dL ≠ 0 := nonZeroDivisors.ne_zero hdL
    have hdR0 : dR ≠ 0 := nonZeroDivisors.ne_zero hdR
    have hdL' : algebraMap (Poly1 k) (FuncField k) dL ≠ 0 := by
      intro h
      exact hdL0 (IsFractionRing.injective (Poly1 k) (FuncField k) (by simpa using h))
    have hdR' : algebraMap (Poly1 k) (FuncField k) dR ≠ 0 := by
      intro h
      exact hdR0 (IsFractionRing.injective (Poly1 k) (FuncField k) (by simpa using h))
    have hmulL : algebraMap (Poly1 k) (FuncField k) dL * f =
        algebraMap (Poly1 k) (FuncField k) pL := by
      rw [← hf, mul_div_cancel₀ _ hdL']
    have hmulR : algebraMap (Poly1 k) (FuncField k) dR * g =
        algebraMap (Poly1 k) (FuncField k) pR := by
      rw [← hg, mul_div_cancel₀ _ hdR']
    refine ⟨dL, dR, hdL0, hdR0, denomPoly k pL pR, ?_⟩
    rw [embedPoly_denomPoly, denomElem, denomElem, Algebra.TensorProduct.tmul_mul_tmul, hmulL, hmulR]
  | add r₁ r₂ hr₁ hr₂ =>
    obtain ⟨dL₁, dR₁, hL₁, hR₁, b₁, hb₁⟩ := hr₁
    obtain ⟨dL₂, dR₂, hL₂, hR₂, b₂, hb₂⟩ := hr₂
    refine ⟨dL₁ * dL₂, dR₁ * dR₂, mul_ne_zero hL₁ hL₂, mul_ne_zero hR₁ hR₂,
      denomPoly k dL₂ dR₂ * b₁ + denomPoly k dL₁ dR₁ * b₂, ?_⟩
    rw [denomElem_mul, mul_add, map_add, map_mul, map_mul,
      embedPoly_denomPoly, embedPoly_denomPoly]
    calc
      denomElem k dL₁ dR₁ * denomElem k dL₂ dR₂ * r₁ +
          denomElem k dL₁ dR₁ * denomElem k dL₂ dR₂ * r₂
        = denomElem k dL₂ dR₂ * (denomElem k dL₁ dR₁ * r₁) +
          denomElem k dL₁ dR₁ * (denomElem k dL₂ dR₂ * r₂) := by ring
      _ = denomElem k dL₂ dR₂ * embedPoly k b₁ +
          denomElem k dL₁ dR₁ * embedPoly k b₂ := by rw [hb₁, hb₂]

private lemma exists_clear_denom_finsupp (k : Type) [Field k] {n : ℕ}
    (z : Idx n →₀ EnvAlg k) :
    ∃ (dL dR : Poly1 k), dL ≠ 0 ∧ dR ≠ 0 ∧ ∃ w : Idx n →₀ Poly2 k,
      denomElem k dL dR • z =
        Finsupp.mapRange.addMonoidHom (embedPoly k).toRingHom.toAddMonoidHom w := by
  induction z using Finsupp.induction_linear with
  | zero =>
    exact ⟨1, 1, one_ne_zero, one_ne_zero, 0, by simp⟩
  | single s r =>
    obtain ⟨dL, dR, hL, hR, b, hb⟩ := exists_clear_denom_elem k r
    refine ⟨dL, dR, hL, hR, Finsupp.single s b, ?_⟩
    change denomElem k dL dR • Finsupp.single s r =
      Finsupp.mapRange (embedPoly k) (map_zero _) (Finsupp.single s b)
    rw [Finsupp.smul_single, smul_eq_mul, Finsupp.mapRange_single, hb]
  | add z₁ z₂ hz₁ hz₂ =>
    obtain ⟨dL₁, dR₁, hL₁, hR₁, w₁, hw₁⟩ := hz₁
    obtain ⟨dL₂, dR₂, hL₂, hR₂, w₂, hw₂⟩ := hz₂
    refine ⟨dL₁ * dL₂, dR₁ * dR₂, mul_ne_zero hL₁ hL₂, mul_ne_zero hR₁ hR₂,
      denomPoly k dL₂ dR₂ • w₁ + denomPoly k dL₁ dR₁ • w₂, ?_⟩
    rw [denomElem_mul, smul_add, map_add]
    have hsmul : ∀ (c : Poly2 k) (w : Idx n →₀ Poly2 k),
        Finsupp.mapRange.addMonoidHom (embedPoly k).toRingHom.toAddMonoidHom (c • w) =
          embedPoly k c •
            Finsupp.mapRange.addMonoidHom (embedPoly k).toRingHom.toAddMonoidHom w := by
      intro c w
      ext s
      change embedPoly k ((c • w) s) = embedPoly k c * embedPoly k (w s)
      simp [map_mul]
    rw [hsmul, hsmul, embedPoly_denomPoly, embedPoly_denomPoly, ← hw₁, ← hw₂]
    ext s
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring

/-! ### Part 5: Exactness of the Koszul complex over `F ⊗[k] F` and vanishing of `Hom(-, F)` -/

private noncomputable def toFunc (k : Type) [Field k] (x : diagModule k) : FuncField k := x

private noncomputable def oneDiag (k : Type) [Field k] : diagModule k :=
  (1 : FuncField k)

private lemma smul_diagModule (k : Type) [Field k] (r : EnvAlg k) (x : diagModule k) :
    toFunc k (r • x) =
      Algebra.TensorProduct.lmul' k (S := FuncField k) r * toFunc k x :=
  rfl

private lemma tElem_smul_diagModule (k : Type) [Field k] (i : ℕ) (x : diagModule k) :
    (tElem k i • x : diagModule k) = 0 := by
  change Algebra.TensorProduct.lmul' k (S := FuncField k) (tElem k i) * toFunc k x = 0
  simp [tElem, Algebra.TensorProduct.lmul'_apply_tmul]

private noncomputable def augLinear (k : Type) [Field k] :
    (Idx 0 →₀ EnvAlg k) →ₗ[EnvAlg k] diagModule k :=
  Finsupp.lsum (EnvAlg k) fun _ => (LinearMap.id (R := EnvAlg k)).smulRight (oneDiag k)

private lemma augLinear_single (k : Type) [Field k] (s : Idx 0) (r : EnvAlg k) :
    toFunc k (augLinear k (Finsupp.single s r)) =
      Algebra.TensorProduct.lmul' k (S := FuncField k) r := by
  have h : augLinear k (Finsupp.single s r) = r • oneDiag k := by
    simp [augLinear, Finsupp.lsum_single]
  rw [h, smul_diagModule]
  exact mul_one _

private lemma augLinear_surjective (k : Type) [Field k] : Function.Surjective (augLinear k) := by
  intro f
  refine ⟨Finsupp.single ⟨∅, rfl⟩ (TensorProduct.tmul k (toFunc k f) 1), ?_⟩
  change toFunc k (augLinear k (Finsupp.single ⟨∅, rfl⟩ (TensorProduct.tmul k (toFunc k f) 1))) =
    toFunc k f
  rw [augLinear_single, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

private lemma map_koszulDiff_eq_zero (k : Type) [Field k] (n : ℕ)
    (φ : (Idx n →₀ EnvAlg k) →ₗ[EnvAlg k] diagModule k)
    (x : Idx (n + 1) →₀ EnvAlg k) :
    φ (koszulDiff (tElem k) n x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s r =>
    rw [koszulDiff_single, map_smul]
    suffices h0 : φ (koszulDiffBasis (tElem k) s) = 0 by rw [h0, smul_zero]
    unfold koszulDiffBasis
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [dif_pos hi]
    have hsm :
        Finsupp.single
          (⟨s.1.erase i, by rw [Finset.card_erase_of_mem hi, s.2]; exact Nat.add_sub_cancel n 1⟩ : Idx n)
          ((-1 : EnvAlg k) ^ rankIn s.1 i * tElem k i) =
        tElem k i •
          Finsupp.single
            (⟨s.1.erase i, by rw [Finset.card_erase_of_mem hi, s.2]; exact Nat.add_sub_cancel n 1⟩ : Idx n)
            ((-1 : EnvAlg k) ^ rankIn s.1 i) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
    rw [hsm, map_smul, tElem_smul_diagModule]

private lemma koszul_exact_zero (k : Type) [Field k] (z : Idx 0 →₀ EnvAlg k)
    (hz : augLinear k z = 0) :
    ∃ y : Idx 1 →₀ EnvAlg k, koszulDiff (tElem k) 0 y = z := by
  have hz_single : z = Finsupp.single ⟨∅, rfl⟩ (z ⟨∅, rfl⟩) := by
    ext s
    have hs : s = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.mp s.2)
    subst hs
    simp
  set r : EnvAlg k := z ⟨∅, rfl⟩
  have hlmul : Algebra.TensorProduct.lmul' k (S := FuncField k) r = 0 := by
    have h1 : toFunc k (augLinear k (Finsupp.single ⟨∅, rfl⟩ r)) = 0 := by
      rw [← hz_single, hz]
      rfl
    rwa [augLinear_single] at h1
  obtain ⟨dL, dR, hL, hR, p, hp⟩ := exists_clear_denom_elem k r
  obtain ⟨u, hu⟩ := denomElem_isUnit k hL hR
  have hev : evB k p = 0 := by
    apply IsFractionRing.injective (Poly1 k) (FuncField k)
    rw [map_zero, ← lmul'_embedPoly, ← hp, map_mul, hlmul, mul_zero]
  let S : Finset ℕ := p.vars.biUnion fun v =>
    match v with
    | Sum.inl _ => ∅
    | Sum.inr j => {j}
  let m : ℕ := S.sup id + 1
  have hvars : ∀ j, Sum.inr j ∈ p.vars → j < m := by
    intro j hj
    have hjS : j ∈ S := by
      refine Finset.mem_biUnion.mpr ⟨Sum.inr j, hj, ?_⟩
      simp
    have hle : j ≤ S.sup id := Finset.le_sup (f := id) hjS
    exact Nat.lt_succ_of_le hle
  obtain ⟨v, hv⟩ := poly_koszul_exact_zero k m p hvars hev
  have hv_full : koszulDiff (Yvar k) 0 v = Finsupp.single ⟨∅, rfl⟩ p := by
    apply Finsupp.ext
    intro s
    have hs : s = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.mp s.2)
    subst hs
    simpa using hv
  refine ⟨((u⁻¹ : (EnvAlg k)ˣ) : EnvAlg k) •
    Finsupp.mapRange.addMonoidHom (embedPoly k).toRingHom.toAddMonoidHom v, ?_⟩
  rw [map_smul, ← mapRange_koszulDiff (embedPoly k).toRingHom (Yvar k) (tElem k) (embedPoly_Yvar k),
    hv_full]
  change ((u⁻¹ : (EnvAlg k)ˣ) : EnvAlg k) •
    Finsupp.mapRange (embedPoly k) (map_zero _) (Finsupp.single ⟨∅, rfl⟩ p) = z
  rw [Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, ← hp, ← hu, ← mul_assoc,
    Units.inv_mul, one_mul, ← hz_single]

private lemma koszul_exact_pos (k : Type) [Field k] (n : ℕ) (z : Idx (n + 1) →₀ EnvAlg k)
    (hz : koszulDiff (tElem k) n z = 0) :
    ∃ y : Idx (n + 2) →₀ EnvAlg k, koszulDiff (tElem k) (n + 1) y = z := by
  obtain ⟨dL, dR, hL, hR, w, hw⟩ := exists_clear_denom_finsupp k z
  obtain ⟨u, hu⟩ := denomElem_isUnit k hL hR
  have hdw : koszulDiff (Yvar k) n w = 0 := by
    have hmap :
        Finsupp.mapRange.addMonoidHom (embedPoly k).toRingHom.toAddMonoidHom
          (koszulDiff (Yvar k) n w) = 0 := by
      rw [mapRange_koszulDiff (embedPoly k).toRingHom (Yvar k) (tElem k) (embedPoly_Yvar k),
        ← hw, map_smul, hz, smul_zero]
    apply Finsupp.ext
    intro s
    apply embedPoly_injective k
    have hs := congrArg (fun f : Idx n →₀ EnvAlg k => f s) hmap
    change embedPoly k (koszulDiff (Yvar k) n w s) = 0 at hs
    rw [Finsupp.zero_apply, map_zero]
    exact hs
  let S : Finset ℕ := w.support.biUnion fun s =>
    s.1 ∪ (w s).vars.biUnion fun v =>
      match v with
      | Sum.inl _ => ∅
      | Sum.inr j => {j}
  let m : ℕ := S.sup id + 1
  have hidx : ∀ s ∈ w.support, ∀ i ∈ s.1, i < m := by
    intro s hs i hi
    have hiS : i ∈ S :=
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ hi⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hiS)
  have hvars : ∀ s ∈ w.support, ∀ j, Sum.inr j ∈ (w s).vars → j < m := by
    intro s hs j hj
    have hjS : j ∈ S :=
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨Sum.inr j, hj, by simp⟩)⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hjS)
  obtain ⟨v, hv⟩ := poly_koszul_exact_pos k m n w hidx hvars hdw
  refine ⟨((u⁻¹ : (EnvAlg k)ˣ) : EnvAlg k) •
    Finsupp.mapRange.addMonoidHom (embedPoly k).toRingHom.toAddMonoidHom v, ?_⟩
  rw [map_smul,
    ← mapRange_koszulDiff (embedPoly k).toRingHom (Yvar k) (tElem k) (embedPoly_Yvar k),
    hv, ← hw]
  apply Finsupp.ext
  intro s
  simp only [Finsupp.smul_apply, smul_eq_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]

/-! ### Part 6: Dimension shifting for `Abelian.Ext` from a projective resolution with zero `Hom` differentials -/

private def eqToAddEquiv {α : Type*} {F : α → Type*} [∀ a, Add (F a)]
    {a b : α} (h : a = b) : F a ≃+ F b := by
  subst h
  exact AddEquiv.refl (F a)

private noncomputable def extZeroEquiv {R : Type} [CommRing R]
    (M : ModuleCat.{0} R) (P Z : ℕ → ModuleCat.{0} R)
    (i : ∀ n, Z (n + 1) ⟶ P n) (p : ∀ n, P n ⟶ Z n)
    (hi_p : ∀ n, i n ≫ p n = 0)
    (hS : ∀ n, (ShortComplex.mk (i n) (p n) (hi_p n)).ShortExact)
    (hzero : ∀ n (φ : P n ⟶ M), i n ≫ φ = 0) (k : ℕ) :
    Abelian.Ext (Z k) M 0 ≃+ (P k ⟶ M) := by
  let S := ShortComplex.mk (i k) (p k) (hi_p k)
  have hSk : S.ShortExact := hS k
  haveI : Epi (p k) := hSk.epi_g
  let f₀ : Abelian.Ext (Z k) M 0 →+ Abelian.Ext (P k) M 0 :=
    (Abelian.Ext.mk₀ (p k)).precomp M (zero_add 0)
  have hinj : Function.Injective f₀ := Abelian.Ext.precomp_mk₀_injective_of_epi M (p k)
  have hsurj : Function.Surjective f₀ := by
    intro x₂
    have hx₂ : (Abelian.Ext.mk₀ (i k)).comp x₂ (zero_add 0) = 0 := by
      rw [← Abelian.Ext.mk₀_addEquiv₀_apply x₂, Abelian.Ext.mk₀_comp_mk₀, hzero k _,
        Abelian.Ext.mk₀_zero]
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₂ hSk M x₂ hx₂
    exact ⟨x₁, hx₁⟩
  exact (AddEquiv.ofBijective f₀ ⟨hinj, hsurj⟩).trans Abelian.Ext.addEquiv₀

private noncomputable def extShiftEquiv {R : Type} [CommRing R]
    (M : ModuleCat.{0} R) (P Z : ℕ → ModuleCat.{0} R) (hP : ∀ n, Projective (P n))
    (i : ∀ n, Z (n + 1) ⟶ P n) (p : ∀ n, P n ⟶ Z n)
    (hi_p : ∀ n, i n ≫ p n = 0)
    (hS : ∀ n, (ShortComplex.mk (i n) (p n) (hi_p n)).ShortExact)
    (hzero : ∀ n (φ : P n ⟶ M), i n ≫ φ = 0) (k m : ℕ) :
    Abelian.Ext (Z (k + 1)) M m ≃+ Abelian.Ext (Z k) M (m + 1) := by
  let S := ShortComplex.mk (i k) (p k) (hi_p k)
  have hSk : S.ShortExact := hS k
  haveI : Projective (P k) := hP k
  let δ : Abelian.Ext (Z (k + 1)) M m →+ Abelian.Ext (Z k) M (m + 1) :=
    hSk.extClass.precomp M (Nat.add_comm 1 m)
  have hinj : Function.Injective δ := by
    rw [injective_iff_map_eq_zero]
    intro x₁ hx₁
    change hSk.extClass.comp x₁ (Nat.add_comm 1 m) = 0 at hx₁
    obtain ⟨x₂, hx₂⟩ :=
      Abelian.Ext.contravariant_sequence_exact₁ hSk M x₁ (Nat.add_comm 1 m) hx₁
    cases m with
    | zero =>
      rw [← hx₂, ← Abelian.Ext.mk₀_addEquiv₀_apply x₂, Abelian.Ext.mk₀_comp_mk₀,
        hzero k _, Abelian.Ext.mk₀_zero]
    | succ m' =>
      have hx₂0 : x₂ = 0 := Abelian.Ext.eq_zero_of_projective x₂
      rw [← hx₂, hx₂0, Abelian.Ext.comp_zero]
  have hsurj : Function.Surjective δ := by
    intro x₃
    have hx₃ : (Abelian.Ext.mk₀ (p k)).comp x₃ (zero_add (m + 1)) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hSk M x₃ hx₃ (Nat.add_comm 1 m)
    exact ⟨x₁, hx₁⟩
  exact AddEquiv.ofBijective δ ⟨hinj, hsurj⟩

private noncomputable def extEquivOfSyzygies {R : Type} [CommRing R]
    (M : ModuleCat.{0} R) (P Z : ℕ → ModuleCat.{0} R) (hP : ∀ n, Projective (P n))
    (i : ∀ n, Z (n + 1) ⟶ P n) (p : ∀ n, P n ⟶ Z n)
    (hi_p : ∀ n, i n ≫ p n = 0)
    (hS : ∀ n, (ShortComplex.mk (i n) (p n) (hi_p n)).ShortExact)
    (hzero : ∀ n (φ : P n ⟶ M), i n ≫ φ = 0) :
    ∀ (n k : ℕ), Abelian.Ext (Z k) M n ≃+ (P (k + n) ⟶ M)
  | 0, k =>
    extZeroEquiv M P Z i p hi_p hS hzero k
  | n + 1, k =>
    ((extShiftEquiv M P Z hP i p hi_p hS hzero k n).symm.trans
      (extEquivOfSyzygies M P Z hP i p hi_p hS hzero n (k + 1))).trans
      (eqToAddEquiv (F := fun t => P t ⟶ M) (by omega))

/-! ### Part 7: Assembly of the Koszul syzygies and final isomorphism -/

private noncomputable abbrev submoduleObj {R : Type} [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] (S : Submodule R M) : ModuleCat.{0} R :=
  ModuleCat.of R S

private noncomputable def koszulP (k : Type) [Field k] (n : ℕ) : ModuleCat.{0} (EnvAlg k) :=
  ModuleCat.of (EnvAlg k) (Idx n →₀ EnvAlg k)

private noncomputable def koszulZ (k : Type) [Field k] : ℕ → ModuleCat.{0} (EnvAlg k)
  | 0 => diagModule k
  | 1 => submoduleObj (Idx 0 →₀ EnvAlg k) (LinearMap.ker (augLinear k))
  | n + 2 => submoduleObj (Idx (n + 1) →₀ EnvAlg k) (LinearMap.ker (koszulDiff (tElem k) n))

private noncomputable def koszulI (k : Type) [Field k] :
    ∀ n, koszulZ k (n + 1) ⟶ koszulP k n
  | 0 => (ModuleCat.homEquiv (M := koszulZ k 1) (N := koszulP k 0)).symm
      (LinearMap.ker (augLinear k)).subtype
  | n + 1 => (ModuleCat.homEquiv (M := koszulZ k (n + 2)) (N := koszulP k (n + 1))).symm
      (LinearMap.ker (koszulDiff (tElem k) n)).subtype

private noncomputable def koszulPrj (k : Type) [Field k] :
    ∀ n, koszulP k n ⟶ koszulZ k n
  | 0 => (ModuleCat.homEquiv (M := koszulP k 0) (N := diagModule k)).symm (augLinear k)
  | 1 => (ModuleCat.homEquiv (M := koszulP k 1) (N := koszulZ k 1)).symm
      ((koszulDiff (tElem k) 0).codRestrict (LinearMap.ker (augLinear k))
        (fun x => map_koszulDiff_eq_zero k 0 (augLinear k) x))
  | n + 2 => (ModuleCat.homEquiv (M := koszulP k (n + 2)) (N := koszulZ k (n + 2))).symm
      ((koszulDiff (tElem k) (n + 1)).codRestrict (LinearMap.ker (koszulDiff (tElem k) n))
        (fun x => koszulDiff_comp_koszulDiff (tElem k) n x))

private lemma koszulI_comp_koszulPrj (k : Type) [Field k] :
    ∀ n, koszulI k n ≫ koszulPrj k n = 0
  | 0 => ModuleCat.hom_ext (LinearMap.ext fun (x : LinearMap.ker (augLinear k)) => x.2)
  | 1 => ModuleCat.hom_ext (LinearMap.ext fun (x : LinearMap.ker (koszulDiff (tElem k) 0)) =>
      Subtype.ext x.2)
  | n + 2 => ModuleCat.hom_ext (LinearMap.ext fun (x : LinearMap.ker (koszulDiff (tElem k) (n + 1))) =>
      Subtype.ext x.2)

private lemma koszulShortExact (k : Type) [Field k] (n : ℕ) :
    (ShortComplex.mk (koszulI k n) (koszulPrj k n) (koszulI_comp_koszulPrj k n)).ShortExact := by
  cases n with
  | zero =>
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · intro x
      constructor
      · intro hx
        exact ⟨(⟨x, hx⟩ : LinearMap.ker (augLinear k)), rfl⟩
      · rintro ⟨(y : LinearMap.ker (augLinear k)), rfl⟩
        exact y.2
    · exact Subtype.val_injective
    · exact augLinear_surjective k
  | succ m =>
    cases m with
    | zero =>
      refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
      · intro x
        constructor
        · intro hx
          have hx' : koszulDiff (tElem k) 0 x = 0 :=
            congrArg (Subtype.val : LinearMap.ker (augLinear k) → _) hx
          exact ⟨(⟨x, hx'⟩ : LinearMap.ker (koszulDiff (tElem k) 0)), rfl⟩
        · rintro ⟨(y : LinearMap.ker (koszulDiff (tElem k) 0)), rfl⟩
          exact Subtype.ext (a1 := (⟨koszulDiff (tElem k) 0 y.1,
            map_koszulDiff_eq_zero k 0 (augLinear k) y.1⟩ : LinearMap.ker (augLinear k)))
            (a2 := 0) y.2
      · exact Subtype.val_injective
      · intro (z : LinearMap.ker (augLinear k))
        obtain ⟨y, hy⟩ := koszul_exact_zero k z.1 z.2
        exact ⟨y, Subtype.ext hy⟩
    | succ m' =>
      refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
      · intro x
        constructor
        · intro hx
          have hx' : koszulDiff (tElem k) (m' + 1) x = 0 :=
            congrArg (Subtype.val : LinearMap.ker (koszulDiff (tElem k) m') → _) hx
          exact ⟨(⟨x, hx'⟩ : LinearMap.ker (koszulDiff (tElem k) (m' + 1))), rfl⟩
        · rintro ⟨(y : LinearMap.ker (koszulDiff (tElem k) (m' + 1))), rfl⟩
          exact Subtype.ext (a1 := (⟨koszulDiff (tElem k) (m' + 1) y.1,
            koszulDiff_comp_koszulDiff (tElem k) m' y.1⟩ : LinearMap.ker (koszulDiff (tElem k) m')))
            (a2 := 0) y.2
      · exact Subtype.val_injective
      · intro (z : LinearMap.ker (koszulDiff (tElem k) m'))
        obtain ⟨y, hy⟩ := koszul_exact_pos k m' z.1 z.2
        exact ⟨y, Subtype.ext hy⟩

private lemma koszulI_comp_hom_diag (k : Type) [Field k] :
    ∀ n (φ : koszulP k n ⟶ diagModule k), koszulI k n ≫ φ = 0
  | 0, φ => ModuleCat.hom_ext (LinearMap.ext fun (x : LinearMap.ker (augLinear k)) => by
      obtain ⟨y, hy⟩ := koszul_exact_zero k x.1 x.2
      change φ.hom x.1 = 0
      rw [← hy]
      exact map_koszulDiff_eq_zero k 0 φ.hom y)
  | n + 1, φ => ModuleCat.hom_ext (LinearMap.ext fun (x : LinearMap.ker (koszulDiff (tElem k) n)) => by
      obtain ⟨y, hy⟩ := koszul_exact_pos k n x.1 x.2
      change φ.hom x.1 = 0
      rw [← hy]
      exact map_koszulDiff_eq_zero k (n + 1) φ.hom y)

private lemma koszulP_projective (k : Type) [Field k] (n : ℕ) :
    Projective (koszulP k n) :=
  ModuleCat.projective_of_free (M := koszulP k n)
    (Finsupp.basisSingleOne : Module.Basis (Idx n) (EnvAlg k) (Idx n →₀ EnvAlg k))

private noncomputable def diagToFunc (k : Type) [Field k] :
    diagModule k ≃+ FuncField k where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def homFreeDiagEquiv (k : Type) [Field k] (n : ℕ) :
    (koszulP k n ⟶ diagModule k) ≃+ (Idx n → FuncField k) where
  toFun φ s := diagToFunc k (φ.hom (Finsupp.single s (1 : EnvAlg k)))
  invFun g := (ModuleCat.homEquiv (M := koszulP k n) (N := diagModule k)).symm
    (Finsupp.lsum (EnvAlg k) fun s =>
      (LinearMap.id (R := EnvAlg k)).smulRight ((diagToFunc k).symm (g s)))
  left_inv φ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Finsupp.lsum (EnvAlg k) fun s =>
      (LinearMap.id (R := EnvAlg k)).smulRight
        ((diagToFunc k).symm (diagToFunc k (φ.hom (Finsupp.single s (1 : EnvAlg k)))))) x =
      φ.hom x
    induction x using Finsupp.induction_linear with
    | zero => exact (map_zero _).trans (map_zero φ.hom).symm
    | add a b ha hb =>
      exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add φ.hom a b).symm)
    | single s r =>
      have hL : (Finsupp.lsum (EnvAlg k) fun t =>
          (LinearMap.id (R := EnvAlg k)).smulRight
            ((diagToFunc k).symm (diagToFunc k (φ.hom (Finsupp.single t (1 : EnvAlg k))))))
          (Finsupp.single s r) = r • φ.hom (Finsupp.single s (1 : EnvAlg k)) := by
        simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
          AddEquiv.symm_apply_apply]
      have hsm : Finsupp.single s r = r • Finsupp.single s (1 : EnvAlg k) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact hL.trans ((map_smul φ.hom r (Finsupp.single s (1 : EnvAlg k))).symm.trans
        (congrArg φ.hom hsm.symm))
  right_inv g := by
    funext s
    change diagToFunc k ((Finsupp.lsum (EnvAlg k) (fun t =>
      (LinearMap.id (R := EnvAlg k)).smulRight ((diagToFunc k).symm (g t))))
      (Finsupp.single s (1 : EnvAlg k))) = g s
    simp [Finsupp.lsum_single]
  map_add' _ _ := rfl

private noncomputable def mainEquiv (k : Type) [Field k] (n : ℕ) :
    CategoryTheory.Abelian.Ext (diagModule k) (diagModule k) n ≃+
      ({s : Finset ℕ // s.card = n} → FuncField k) :=
  (extEquivOfSyzygies (diagModule k) (koszulP k) (koszulZ k) (koszulP_projective k)
    (koszulI k) (koszulPrj k) (koszulI_comp_koszulPrj k) (koszulShortExact k)
    (koszulI_comp_hom_diag k) n 0).trans
    ((eqToAddEquiv (F := fun t => koszulP k t ⟶ diagModule k) (Nat.zero_add n)).trans
      (homFreeDiagEquiv k n))

end OMA_mo_490678_Proof

theorem OMA.solution : type_of% @OMA.S_mo_490678.main := fun k _ _ n =>
  ⟨OMA_mo_490678_Proof.mainEquiv k n⟩
