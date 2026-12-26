import OMAStatements.S_mo_489842

namespace OMA.S_mo_489842_Proof

open OMA.S_mo_489842

private lemma algebra_trace_eq_mulLeft {K E : Type} [Field K] [CommRing E] [Algebra K E]
    (x : E) : Algebra.trace K E x = LinearMap.trace K E (LinearMap.mulLeft K x) := by
  rw [Algebra.trace_apply]
  congr 1

private lemma weilQuadForm_polarBilin {K E : Type} [Field K] [CommRing E] [Algebra K E]
    (τ : E ≃ₐ[K] E) (hτ : ∀ x : E, τ (τ x) = x) (lam : E) (hlam : τ lam = lam) (x y : E) :
    (weilQuadForm K E τ lam).polarBilin x y = 2 * Algebra.trace K E (lam * (x * τ y)) := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  change Algebra.trace K E (lam * ((x + y) * τ (x + y))) -
      Algebra.trace K E (lam * (x * τ x)) -
      Algebra.trace K E (lam * (y * τ y)) = 2 * Algebra.trace K E (lam * (x * τ y))
  have h1 : lam * ((x + y) * τ (x + y)) =
      lam * (x * τ x) + lam * (y * τ y) + lam * (x * τ y) + lam * (τ x * y) := by
    rw [map_add]
    ring
  rw [h1, map_add, map_add, map_add]
  have h2 : Algebra.trace K E (lam * (τ x * y)) = Algebra.trace K E (lam * (x * τ y)) := by
    rw [← Algebra.trace_eq_of_algEquiv τ (lam * (τ x * y))]
    congr 1
    rw [map_mul, map_mul, hlam, hτ]
  rw [h2]
  ring

private lemma det_fromBlocks_of_commute {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι K) (hAC : A * C = C * A) :
    (Matrix.fromBlocks A B C D).det = (A * D - C * B).det := by
  let eC : K →+* Polynomial K := Polynomial.C
  let P : Matrix ι ι (Polynomial K) := (-A).charmatrix
  let Q : Matrix ι ι (Polynomial K) := eC.mapMatrix B
  let R : Matrix ι ι (Polynomial K) := eC.mapMatrix C
  let S : Matrix ι ι (Polynomial K) := (-D).charmatrix
  have hPR : P * R = R * P := by
    have h1 : Matrix.scalar ι (Polynomial.X : Polynomial K) * R =
        R * Matrix.scalar ι (Polynomial.X : Polynomial K) := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      exact mul_comm _ _
    have h2 : eC.mapMatrix (-A) * R = R * eC.mapMatrix (-A) := by
      ext i j
      have hij : ((-A) * C) i j = (C * (-A)) i j := by
        rw [Matrix.neg_mul, Matrix.mul_neg, hAC]
      have hL : (eC.mapMatrix (-A) * R) i j = eC (((-A) * C) i j) := by
        simp [R, Matrix.mul_apply, RingHom.mapMatrix_apply, map_sum, map_mul]
      have hR : (R * eC.mapMatrix (-A)) i j = eC ((C * (-A)) i j) := by
        simp [R, Matrix.mul_apply, RingHom.mapMatrix_apply, map_sum, map_mul]
      rw [hL, hR, hij]
    change (Matrix.scalar ι (Polynomial.X : Polynomial K) - eC.mapMatrix (-A)) * R =
      R * (Matrix.scalar ι (Polynomial.X : Polynomial K) - eC.mapMatrix (-A))
    rw [Matrix.sub_mul, Matrix.mul_sub, h1, h2]
  have hblock :
      Matrix.fromBlocks (1 : Matrix ι ι (Polynomial K)) 0 (-R) P * Matrix.fromBlocks P Q R S =
        Matrix.fromBlocks P Q 0 (P * S - R * Q) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, ← hPR, neg_add_cancel]
    congr 1
    rw [sub_eq_add_neg, add_comm]
  have hdet_mul : P.det * (Matrix.fromBlocks P Q R S).det = P.det * (P * S - R * Q).det := by
    have h := congr_arg Matrix.det hblock
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul] at h
    exact h
  have hP_ne : P.det ≠ 0 := (Matrix.charpoly_monic (-A)).ne_zero
  have hdet_poly : (Matrix.fromBlocks P Q R S).det = (P * S - R * Q).det :=
    mul_left_cancel₀ hP_ne hdet_mul
  let ev0 : Polynomial K →+* K := Polynomial.evalRingHom 0
  have heP : ∀ i j : ι, ev0 (P i j) = A i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [ev0, P, Matrix.charmatrix_apply_eq]
    · simp [ev0, P, Matrix.charmatrix_apply_ne _ _ _ hij]
  have heS : ∀ i j : ι, ev0 (S i j) = D i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [ev0, S, Matrix.charmatrix_apply_eq]
    · simp [ev0, S, Matrix.charmatrix_apply_ne _ _ _ hij]
  have hev := congr_arg ev0 hdet_poly
  rw [RingHom.map_det, RingHom.map_det] at hev
  have hLHS : ev0.mapMatrix (Matrix.fromBlocks P Q R S) = Matrix.fromBlocks A B C D := by
    ext (i | i) (j | j)
    · simp [RingHom.mapMatrix_apply, heP]
    · simp [RingHom.mapMatrix_apply, Q, eC, ev0]
    · simp [RingHom.mapMatrix_apply, R, eC, ev0]
    · simp [RingHom.mapMatrix_apply, heS]
  have hRHS : ev0.mapMatrix (P * S - R * Q) = A * D - C * B := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
      map_sub, map_sum, map_mul, heP, heS]
    simp [Q, R, eC, ev0]
  rw [hLHS, hRHS] at hev
  exact hev

private lemma det_mulLeft_eq_one_of_norm_one {K E : Type} [Field K] [NeZero (2 : K)]
    [CommRing E] [Algebra K E] [Module.Finite K E]
    (τ : E ≃ₐ[K] E) (hτ : ∀ x : E, τ (τ x) = x)
    (u : Eˣ) (hu : τ (u : E) = -(u : E))
    (t : E) (ht : t * τ t = 1) :
    LinearMap.det (LinearMap.mulLeft K t) = 1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have htwo : ∀ y : E, (2 : K)⁻¹ • (y + y) = y := fun y => by
    have hy : y + y = (2 : K) • y := by
      rw [show (2 : K) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [hy, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hu_inv : τ ((u⁻¹ : Eˣ) : E) = -((u⁻¹ : Eˣ) : E) := by
    have h1 : (u : E) * τ ((u⁻¹ : Eˣ) : E) = -1 := by
      have h0 := congr_arg τ (Units.mul_inv u)
      rw [map_mul, map_one, hu, neg_mul] at h0
      exact neg_eq_iff_eq_neg.mp h0
    calc τ ((u⁻¹ : Eˣ) : E)
        = ((u⁻¹ : Eˣ) : E) * ((u : E) * τ ((u⁻¹ : Eˣ) : E)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : Eˣ) : E) * (-1) := by rw [h1]
      _ = -((u⁻¹ : Eˣ) : E) := by ring
  let F : Submodule K E :=
    { carrier := { x : E | τ x = x }
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        rw [map_add, hx, hy]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by
        simp only [Set.mem_setOf_eq] at hx ⊢
        rw [map_smul, hx] }
  have hF_mul : ∀ {x y : E}, x ∈ F → y ∈ F → x * y ∈ F := fun {x y} hx hy => by
    simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq] at hx hy ⊢
    rw [map_mul, hx, hy]
  have hF_one : (1 : E) ∈ F := by
    simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, map_one]
  have hF_u2 : (u : E) * (u : E) ∈ F := by
    simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, map_mul, hu, neg_mul, mul_neg, neg_neg]
  let ψ : (F × F) ≃ₗ[K] E :=
    { toFun := fun p => (p.1 : E) + (p.2 : E) * (u : E)
      map_add' := fun p q => by
        change ((p.1 : E) + (q.1 : E)) + ((p.2 : E) + (q.2 : E)) * (u : E) =
          ((p.1 : E) + (p.2 : E) * (u : E)) + ((q.1 : E) + (q.2 : E) * (u : E))
        ring
      map_smul' := fun c p => by
        change c • (p.1 : E) + (c • (p.2 : E)) * (u : E) =
          c • ((p.1 : E) + (p.2 : E) * (u : E))
        rw [smul_mul_assoc, ← smul_add]
      invFun := fun x =>
        (⟨(2 : K)⁻¹ • (x + τ x), by
            simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
              Set.mem_setOf_eq]
            rw [map_smul, map_add, hτ, add_comm]⟩,
         ⟨(2 : K)⁻¹ • ((x - τ x) * ((u⁻¹ : Eˣ) : E)), by
            simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
              Set.mem_setOf_eq]
            rw [map_smul, map_mul, map_sub, hτ, hu_inv]
            congr 1
            ring⟩)
      left_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
        have hx' : τ x = x := hx
        have hy' : τ y = y := hy
        have hτxy : τ (x + y * (u : E)) = x - y * (u : E) := by
          rw [map_add, map_mul, hx', hy', hu]
          ring
        apply Prod.ext <;> apply Subtype.ext
        · change (2 : K)⁻¹ • ((x + y * (u : E)) + τ (x + y * (u : E))) = x
          rw [hτxy, show (x + y * (u : E)) + (x - y * (u : E)) = x + x by ring, htwo]
        · change (2 : K)⁻¹ • (((x + y * (u : E)) - τ (x + y * (u : E))) * ((u⁻¹ : Eˣ) : E)) = y
          rw [hτxy]
          have hsub : ((x + y * (u : E)) - (x - y * (u : E))) * ((u⁻¹ : Eˣ) : E) = y + y := by
            calc ((x + y * (u : E)) - (x - y * (u : E))) * ((u⁻¹ : Eˣ) : E)
                = (y + y) * ((u : E) * ((u⁻¹ : Eˣ) : E)) := by ring
              _ = (y + y) * 1 := by rw [Units.mul_inv]
              _ = y + y := mul_one _
          rw [hsub, htwo]
      right_inv := fun x => by
        change (2 : K)⁻¹ • (x + τ x) +
          ((2 : K)⁻¹ • ((x - τ x) * ((u⁻¹ : Eˣ) : E))) * (u : E) = x
        rw [smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one, ← smul_add,
          show (x + τ x) + (x - τ x) = x + x by ring, htwo] }
  let a : F := (ψ.symm t).1
  let b : F := (ψ.symm t).2
  have ht_eq : t = (a : E) + (b : E) * (u : E) := (ψ.apply_symm_apply t).symm
  have haτ : τ (a : E) = (a : E) := a.2
  have hbτ : τ (b : E) = (b : E) := b.2
  have hτt : τ t = (a : E) - (b : E) * (u : E) := by
    rw [ht_eq, map_add, map_mul, haτ, hbτ, hu]
    ring
  have hnorm : (a : E) * (a : E) - (b : E) * ((b : E) * ((u : E) * (u : E))) = 1 := by
    calc (a : E) * (a : E) - (b : E) * ((b : E) * ((u : E) * (u : E)))
        = ((a : E) + (b : E) * (u : E)) * ((a : E) - (b : E) * (u : E)) := by ring
      _ = t * τ t := by rw [← ht_eq, ← hτt]
      _ = 1 := ht
  let mulF : ∀ (c : E), c ∈ F → (F →ₗ[K] F) := fun c hc =>
    { toFun := fun x => ⟨c * (x : E), hF_mul hc x.2⟩
      map_add' := fun x y => Subtype.ext (mul_add c (x : E) (y : E))
      map_smul' := fun k x => Subtype.ext (mul_smul_comm k c (x : E)) }
  let B := Module.finBasis K F
  let M : ∀ (c : E), c ∈ F → Matrix (Fin (Module.finrank K F)) (Fin (Module.finrank K F)) K :=
    fun c hc => LinearMap.toMatrix B B (mulF c hc)
  have hM_mul : ∀ {c₁ c₂ : E} (hc₁ : c₁ ∈ F) (hc₂ : c₂ ∈ F),
      M (c₁ * c₂) (hF_mul hc₁ hc₂) = M c₁ hc₁ * M c₂ hc₂ := fun {c₁ c₂} hc₁ hc₂ => by
    have hcomp : mulF (c₁ * c₂) (hF_mul hc₁ hc₂) = (mulF c₁ hc₁).comp (mulF c₂ hc₂) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact mul_assoc c₁ c₂ (x : E)
    dsimp only [M]
    rw [hcomp, LinearMap.toMatrix_comp B B B]
  have hM_sub : ∀ {c₁ c₂ : E} (hc₁ : c₁ ∈ F) (hc₂ : c₂ ∈ F),
      M (c₁ - c₂) (F.sub_mem hc₁ hc₂) = M c₁ hc₁ - M c₂ hc₂ := fun {c₁ c₂} hc₁ hc₂ => by
    have hsub : mulF (c₁ - c₂) (F.sub_mem hc₁ hc₂) = mulF c₁ hc₁ - mulF c₂ hc₂ := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact sub_mul c₁ c₂ (x : E)
    dsimp only [M]
    rw [hsub]
    exact map_sub (LinearMap.toMatrix B B) (mulF c₁ hc₁) (mulF c₂ hc₂)
  have hM_one : M 1 hF_one = 1 := by
    have hone : mulF 1 hF_one = LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact one_mul (x : E)
    dsimp only [M]
    rw [hone, LinearMap.toMatrix_id]
  have hM_congr : ∀ {c₁ c₂ : E} (hc₁ : c₁ ∈ F) (hc₂ : c₂ ∈ F),
      c₁ = c₂ → M c₁ hc₁ = M c₂ hc₂ := by
    intro c₁ c₂ hc₁ hc₂ h
    subst h
    rfl
  let fProd : (F × F) →ₗ[K] (F × F) :=
    (ψ.symm : E →ₗ[K] F × F) ∘ₗ LinearMap.mulLeft K t ∘ₗ (ψ.symm.symm : F × F →ₗ[K] E)
  have hfProd_det : LinearMap.det fProd = LinearMap.det (LinearMap.mulLeft K t) :=
    LinearMap.det_conj (LinearMap.mulLeft K t) ψ.symm
  have hbu2 : (b : E) * ((u : E) * (u : E)) ∈ F := hF_mul b.2 hF_u2
  have hfProd_apply : ∀ p : F × F,
      fProd p = (mulF (a : E) a.2 p.1 + mulF ((b : E) * ((u : E) * (u : E))) hbu2 p.2,
                 mulF (b : E) b.2 p.1 + mulF (a : E) a.2 p.2) := by
    intro p
    apply ψ.injective
    change ψ (ψ.symm (t * ψ p)) = _
    rw [ψ.apply_symm_apply]
    change t * ((p.1 : E) + (p.2 : E) * (u : E)) =
      ((a : E) * (p.1 : E) + ((b : E) * ((u : E) * (u : E))) * (p.2 : E)) +
        ((b : E) * (p.1 : E) + (a : E) * (p.2 : E)) * (u : E)
    rw [ht_eq]
    ring
  have hMat : LinearMap.toMatrix (B.prod B) (B.prod B) fProd =
      Matrix.fromBlocks (M (a : E) a.2) (M ((b : E) * ((u : E) * (u : E))) hbu2)
        (M (b : E) b.2) (M (a : E) a.2) := by
    ext (i | i) (j | j)
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁]
      simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inl, hfProd_apply, M,
        LinearMap.toMatrix_apply]
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂]
      simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inl, hfProd_apply, M,
        LinearMap.toMatrix_apply]
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁]
      simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inr, hfProd_apply, M,
        LinearMap.toMatrix_apply]
    · rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂]
      simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inr, hfProd_apply, M,
        LinearMap.toMatrix_apply]
  have hcomm : M (a : E) a.2 * M (b : E) b.2 = M (b : E) b.2 * M (a : E) a.2 := by
    rw [← hM_mul a.2 b.2, ← hM_mul b.2 a.2]
    exact hM_congr (hF_mul a.2 b.2) (hF_mul b.2 a.2) (mul_comm (a : E) (b : E))
  rw [← hfProd_det, ← LinearMap.det_toMatrix (B.prod B) fProd, hMat,
    det_fromBlocks_of_commute _ _ _ _ hcomm,
    ← hM_mul a.2 a.2, ← hM_mul b.2 hbu2, ← hM_sub (hF_mul a.2 a.2) (hF_mul b.2 hbu2),
    hM_congr (F.sub_mem (hF_mul a.2 a.2) (hF_mul b.2 hbu2)) hF_one hnorm, hM_one, Matrix.det_one]

private theorem soundness_proof (K : Type) [Field K] [NeZero (2 : K)] (m : ℕ) :
    Soundness K m := by
  intro E _ _ _ _ het τ hτ ⟨u, hu⟩ lam hlam
  dsimp only
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hlamx : (lam : E) * x = 0 := by
      apply het
      intro z
      have hxz := hx (τ z)
      rw [weilQuadForm_polarBilin τ hτ (lam : E) hlam x (τ z), hτ z, ← mul_assoc] at hxz
      exact (mul_eq_zero.mp hxz).resolve_left h2
    calc x = ((lam⁻¹ : Eˣ) : E) * ((lam : E) * x) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((lam⁻¹ : Eˣ) : E) * 0 := by rw [hlamx]
      _ = 0 := mul_zero _
  · rintro f ⟨t, ht, rfl⟩
    refine ⟨?_, det_mulLeft_eq_one_of_norm_one τ hτ u hu t ht⟩
    intro x
    change Algebra.trace K E ((lam : E) * ((t * x) * τ (t * x))) =
      Algebra.trace K E ((lam : E) * (x * τ x))
    congr 1
    rw [map_mul]
    calc (lam : E) * ((t * x) * (τ t * τ x))
        = (lam : E) * ((t * τ t) * (x * τ x)) := by ring
      _ = (lam : E) * (1 * (x * τ x)) := by rw [ht]
      _ = (lam : E) * (x * τ x) := by rw [one_mul]
  · rintro f ⟨t₁, _, rfl⟩ g ⟨t₂, _, rfl⟩
    ext x
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    ring
  · intro g hgq hgcomm
    let t : E := g 1
    have hg_eq : g = LinearMap.mulLeft K t := by
      ext a
      have h1 := LinearMap.congr_fun (hgcomm a) 1
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at h1
      rw [h1, mul_comm]
      rfl
    refine ⟨t, ?_, hg_eq⟩
    have hq_t : ∀ x : E, (weilQuadForm K E τ (lam : E)) (t * x) =
        (weilQuadForm K E τ (lam : E)) x := fun x => by
      have := hgq x
      rw [hg_eq] at this
      exact this
    have hpolar_t : ∀ x y : E,
        (weilQuadForm K E τ (lam : E)).polarBilin (t * x) (t * y) =
          (weilQuadForm K E τ (lam : E)).polarBilin x y := by
      intro x y
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar, QuadraticMap.polar, ← mul_add, hq_t (x + y), hq_t x, hq_t y]
    have hzero : (lam : E) * (t * τ t - 1) = 0 := by
      apply het
      intro z
      have h1 := hpolar_t 1 (τ z)
      rw [weilQuadForm_polarBilin τ hτ (lam : E) hlam (t * 1) (t * τ z),
        weilQuadForm_polarBilin τ hτ (lam : E) hlam 1 (τ z)] at h1
      have h2' : Algebra.trace K E ((lam : E) * ((t * 1) * τ (t * τ z))) =
          Algebra.trace K E ((lam : E) * (1 * τ (τ z))) :=
        mul_left_cancel₀ h2 h1
      have hsub : Algebra.trace K E ((lam : E) * (t * τ t - 1) * z) = 0 := by
        have hrew : (lam : E) * (t * τ t - 1) * z =
            (lam : E) * ((t * 1) * τ (t * τ z)) - (lam : E) * (1 * τ (τ z)) := by
          rw [map_mul, hτ z]
          ring
        rw [hrew, map_sub, h2', sub_self]
      exact hsub
    have ht1 : t * τ t - 1 = 0 := by
      calc t * τ t - 1 = ((lam⁻¹ : Eˣ) : E) * ((lam : E) * (t * τ t - 1)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((lam⁻¹ : Eˣ) : E) * 0 := by rw [hzero]
        _ = 0 := mul_zero _
    exact sub_eq_zero.mp ht1

private structure IdemPiece {R : Type} [CommRing R] (e : R) where
  val : R
  mul_idem : val * e = val

private lemma IdemPiece.ext {R : Type} [CommRing R] {e : R} {a b : IdemPiece e}
    (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp only [IdemPiece.mk.injEq]
  exact h

private lemma exists_cyclic_vector_of_reduced (K : Type) [Field K] :
    ∀ (d : ℕ) (R : Type) [CommRing R] [Algebra K R] [Module.Finite K R],
      Module.finrank K R = d →
      (∀ r : R, r * r = 0 → r = 0) →
      ∀ (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M]
        (ρ : R →ₐ[K] (M →ₗ[K] M)),
        Function.Injective ρ →
        Module.finrank K R ≤ Module.finrank K M ∧
        (Module.finrank K R = Module.finrank K M →
          ∃ w₀ : M, Function.Bijective (fun r : R => ρ r w₀)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro R _ _ _ hdimR hred M _ _ _ ρ hρ
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨by omega, fun hEq => ?_⟩
      have hsubR : Subsingleton R := Module.finrank_zero_iff.mp hdimR
      have hsubM : Subsingleton M := Module.finrank_zero_iff.mp (hEq.symm.trans hdimR)
      exact ⟨0, fun _ _ _ => Subsingleton.elim _ _, fun m => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hd_pos : 0 < Module.finrank K R := by omega
      by_cases hzd : ∃ r : R, r ≠ 0 ∧ ∃ x : R, x ≠ 0 ∧ r * x = 0
      · obtain ⟨r, hr_ne, x, hx_ne, hrx⟩ := hzd
        let f : R →ₗ[K] R := LinearMap.mulLeft K r
        let I : Submodule K R := LinearMap.range f
        let J : Submodule K R := LinearMap.ker f
        have hdisjIJ : Disjoint I J := by
          rw [Submodule.disjoint_def]
          rintro y ⟨z, hz⟩ hyJ
          change r * z = y at hz
          change r * y = 0 at hyJ
          apply hred
          calc y * y = y * (r * z) := by rw [hz]
            _ = (r * y) * z := by ring
            _ = 0 * z := by rw [hyJ]
            _ = 0 := zero_mul z
        have hsumIJ : Module.finrank K I + Module.finrank K J = Module.finrank K R :=
          LinearMap.finrank_range_add_finrank_ker f
        have hcomplIJ : IsCompl I J :=
          (Submodule.isCompl_iff_disjoint I J hsumIJ.ge).mpr hdisjIJ
        have h1mem : (1 : R) ∈ I ⊔ J := by
          rw [hcomplIJ.codisjoint.eq_top]
          trivial
        obtain ⟨e, heI, e', he'J, hee'_add⟩ := Submodule.mem_sup.mp h1mem
        have hee'_mul : e * e' = 0 := by
          obtain ⟨z, hz⟩ := heI
          change r * z = e at hz
          change r * e' = 0 at he'J
          calc e * e' = (r * z) * e' := by rw [hz]
            _ = (r * e') * z := by ring
            _ = 0 * z := by rw [he'J]
            _ = 0 := zero_mul z
        have he_idem : e * e = e := by
          calc e * e = e * e + e * e' := by rw [hee'_mul, add_zero]
            _ = e * (e + e') := by ring
            _ = e * 1 := by rw [hee'_add]
            _ = e := mul_one e
        have he'_idem : e' * e' = e' := by
          calc e' * e' = e * e' + e' * e' := by rw [hee'_mul, zero_add]
            _ = (e + e') * e' := by ring
            _ = 1 * e' := by rw [hee'_add]
            _ = e' := one_mul e'
        have hr_idem : r * e = r := by
          have hr_e' : r * e' = 0 := he'J
          calc r * e = r * e + r * e' := by rw [hr_e', add_zero]
            _ = r * (e + e') := by ring
            _ = r * 1 := by rw [hee'_add]
            _ = r := mul_one r
        have hx_idem : x * e' = x := by
          obtain ⟨z, hz⟩ := heI
          change r * z = e at hz
          have hx_e : x * e = 0 := by
            calc x * e = x * (r * z) := by rw [hz]
              _ = (r * x) * z := by ring
              _ = 0 * z := by rw [hrx]
              _ = 0 := zero_mul z
          calc x * e' = x * e + x * e' := by rw [hx_e, zero_add]
            _ = x * (e + e') := by ring
            _ = x * 1 := by rw [hee'_add]
            _ = x := mul_one x
        have hdisj_idem : Disjoint (LinearMap.range (LinearMap.mulLeft K e))
            (LinearMap.range (LinearMap.mulLeft K e')) := by
          rw [Submodule.disjoint_def]
          rintro y ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
          change e * z₁ = y at hz₁
          change e' * z₂ = y at hz₂
          calc y = e * z₁ := hz₁.symm
            _ = (e * e) * z₁ := by rw [he_idem]
            _ = e * (e * z₁) := by ring
            _ = e * (e' * z₂) := by rw [hz₁, hz₂]
            _ = (e * e') * z₂ := by ring
            _ = 0 * z₂ := by rw [hee'_mul]
            _ = 0 := zero_mul z₂
        have hcodisj_idem : Codisjoint (LinearMap.range (LinearMap.mulLeft K e))
            (LinearMap.range (LinearMap.mulLeft K e')) := by
          rw [codisjoint_iff, eq_top_iff]
          intro y _
          have hy : e * y + e' * y = y := by
            rw [← add_mul, hee'_add, one_mul]
          rw [← hy]
          exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨y, rfl⟩
        have hsumR_split :
            Module.finrank K (LinearMap.range (LinearMap.mulLeft K e)) +
              Module.finrank K (LinearMap.range (LinearMap.mulLeft K e')) =
              Module.finrank K R :=
          Submodule.finrank_add_eq_of_isCompl ⟨hdisj_idem, hcodisj_idem⟩
        have hpos_e : 0 < Module.finrank K (LinearMap.range (LinearMap.mulLeft K e)) := by
          apply Module.finrank_pos_iff_exists_ne_zero.mpr
          refine ⟨⟨r, ⟨r, by change e * r = r; rw [mul_comm, hr_idem]⟩⟩, ?_⟩
          intro h0
          exact hr_ne (congr_arg Subtype.val h0)
        have hpos_e' : 0 < Module.finrank K (LinearMap.range (LinearMap.mulLeft K e')) := by
          apply Module.finrank_pos_iff_exists_ne_zero.mpr
          refine ⟨⟨x, ⟨x, by change e' * x = x; rw [mul_comm, hx_idem]⟩⟩, ?_⟩
          intro h0
          exact hx_ne (congr_arg Subtype.val h0)
        have hlt_e : Module.finrank K (LinearMap.range (LinearMap.mulLeft K e)) < d := by omega
        have hlt_e' : Module.finrank K (LinearMap.range (LinearMap.mulLeft K e')) < d := by omega
        have hpiece : ∀ (u v : R),
            u * u = u → v * v = v → u * v = 0 → u + v = 1 →
            Module.finrank K (LinearMap.range (LinearMap.mulLeft K u)) < d →
            Module.finrank K (LinearMap.range (LinearMap.mulLeft K u)) ≤
              Module.finrank K (LinearMap.range (ρ u)) ∧
            (Module.finrank K (LinearMap.range (LinearMap.mulLeft K u)) =
              Module.finrank K (LinearMap.range (ρ u)) →
              ∃ w : M, w ∈ LinearMap.range (ρ u) ∧
                (∀ y : R, y * u = y → ρ y w = 0 → y = 0) ∧
                (∀ m : M, m ∈ LinearMap.range (ρ u) → ∃ y : R, y * u = y ∧ ρ y w = m)) := by
          intro u v hu hv huv hadd hlt
          letI : CommRing (IdemPiece u) :=
            { add := fun a b => ⟨a.val + b.val, by rw [add_mul, a.mul_idem, b.mul_idem]⟩
              add_assoc := fun a b c => IdemPiece.ext (add_assoc a.val b.val c.val)
              zero := ⟨0, zero_mul u⟩
              zero_add := fun a => IdemPiece.ext (zero_add a.val)
              add_zero := fun a => IdemPiece.ext (add_zero a.val)
              nsmul := fun n a => ⟨n • a.val, by rw [smul_mul_assoc, a.mul_idem]⟩
              nsmul_zero := fun a => IdemPiece.ext (zero_nsmul a.val)
              nsmul_succ := fun n a => IdemPiece.ext (by
                change (n + 1) • a.val = n • a.val + a.val
                rw [add_nsmul, one_nsmul])
              neg := fun a => ⟨-a.val, by rw [neg_mul, a.mul_idem]⟩
              zsmul := fun n a => ⟨n • a.val, by rw [smul_mul_assoc, a.mul_idem]⟩
              zsmul_zero' := fun a => IdemPiece.ext (zero_zsmul a.val)
              zsmul_succ' := fun n a => IdemPiece.ext (by
                change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
                rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
              zsmul_neg' := fun n a => IdemPiece.ext (by
                change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
                rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
              neg_add_cancel := fun a => IdemPiece.ext (neg_add_cancel a.val)
              add_comm := fun a b => IdemPiece.ext (add_comm a.val b.val)
              mul := fun a b => ⟨a.val * b.val, by rw [mul_assoc, b.mul_idem]⟩
              left_distrib := fun a b c => IdemPiece.ext (left_distrib a.val b.val c.val)
              right_distrib := fun a b c => IdemPiece.ext (right_distrib a.val b.val c.val)
              zero_mul := fun a => IdemPiece.ext (zero_mul a.val)
              mul_zero := fun a => IdemPiece.ext (mul_zero a.val)
              mul_assoc := fun a b c => IdemPiece.ext (mul_assoc a.val b.val c.val)
              one := ⟨u, hu⟩
              one_mul := fun a => IdemPiece.ext (by show u * a.val = a.val; rw [mul_comm, a.mul_idem])
              mul_one := fun a => IdemPiece.ext a.mul_idem
              mul_comm := fun a b => IdemPiece.ext (mul_comm a.val b.val) }
          letI : Algebra K (IdemPiece u) :=
            { smul := fun c a => ⟨c • a.val, by rw [smul_mul_assoc, a.mul_idem]⟩
              algebraMap :=
                { toFun := fun c => ⟨c • u, by rw [smul_mul_assoc, hu]⟩
                  map_one' := IdemPiece.ext (one_smul K u)
                  map_mul' := fun c₁ c₂ => IdemPiece.ext (by
                    change (c₁ * c₂) • u = (c₁ • u) * (c₂ • u)
                    rw [smul_mul_smul_comm, hu])
                  map_zero' := IdemPiece.ext (zero_smul K u)
                  map_add' := fun c₁ c₂ => IdemPiece.ext (add_smul c₁ c₂ u) }
              commutes' := fun c a => IdemPiece.ext (mul_comm (c • u) a.val)
              smul_def' := fun c a => IdemPiece.ext (by
                change c • a.val = (c • u) * a.val
                rw [smul_mul_assoc, mul_comm u a.val, a.mul_idem]) }
          let valLin : IdemPiece u →ₗ[K] R :=
            { toFun := IdemPiece.val
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          haveI : Module.Finite K (IdemPiece u) :=
            Module.Finite.of_injective valLin (fun _ _ h => IdemPiece.ext h)
          let eIu : IdemPiece u ≃ₗ[K] LinearMap.range (LinearMap.mulLeft K u) :=
            { toFun := fun a => ⟨a.val, ⟨a.val, by change u * a.val = a.val; rw [mul_comm, a.mul_idem]⟩⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun y => ⟨y.1, by
                obtain ⟨z, hz⟩ := y.2
                change u * z = y.1 at hz
                rw [← hz]
                calc (u * z) * u = (u * u) * z := by ring
                  _ = u * z := by rw [hu]⟩
              left_inv := fun _ => IdemPiece.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          have hdim_u : Module.finrank K (IdemPiece u) =
              Module.finrank K (LinearMap.range (LinearMap.mulLeft K u)) := eIu.finrank_eq
          have hred_u : ∀ a : IdemPiece u, a * a = 0 → a = 0 := fun a ha =>
            IdemPiece.ext (hred a.val (congr_arg IdemPiece.val ha))
          let Mu : Submodule K M := LinearMap.range (ρ u)
          have hMu_idem : ∀ m : Mu, ρ u m.1 = m.1 := fun m => by
            obtain ⟨w, hw⟩ := m.2
            rw [← hw]
            change (ρ u * ρ u) w = ρ u w
            rw [← map_mul, hu]
          let ρu : IdemPiece u →ₐ[K] (Mu →ₗ[K] Mu) :=
            { toFun := fun a =>
                { toFun := fun m => ⟨ρ a.val m.1, ⟨ρ a.val m.1, by
                    change (ρ u * ρ a.val) m.1 = ρ a.val m.1
                    rw [← map_mul, mul_comm, a.mul_idem]⟩⟩
                  map_add' := fun m₁ m₂ => Subtype.ext (map_add (ρ a.val) m₁.1 m₂.1)
                  map_smul' := fun c m => Subtype.ext (map_smul (ρ a.val) c m.1) }
              map_one' := by
                apply LinearMap.ext
                intro m
                apply Subtype.ext
                exact hMu_idem m
              map_mul' := fun a b => by
                apply LinearMap.ext
                intro m
                apply Subtype.ext
                change ρ (a.val * b.val) m.1 = ρ a.val (ρ b.val m.1)
                rw [map_mul]
                rfl
              map_zero' := by
                apply LinearMap.ext
                intro m
                apply Subtype.ext
                change ρ 0 m.1 = 0
                simp
              map_add' := fun a b => by
                apply LinearMap.ext
                intro m
                apply Subtype.ext
                change ρ (a.val + b.val) m.1 = ρ a.val m.1 + ρ b.val m.1
                simp
              commutes' := fun c => by
                apply LinearMap.ext
                intro m
                apply Subtype.ext
                change ρ (c • u) m.1 = c • m.1
                rw [map_smul, LinearMap.smul_apply, hMu_idem m] }
          have hρu_inj : Function.Injective ρu := by
            intro a b hab
            apply IdemPiece.ext
            apply hρ
            ext m
            have hm : m = ρ u m + ρ v m := by
              have h1 : ρ (u + v) m = m := by rw [hadd, map_one]; rfl
              rw [map_add, LinearMap.add_apply] at h1
              exact h1.symm
            have h1 : ρ a.val (ρ u m) = ρ b.val (ρ u m) :=
              congr_arg Subtype.val (LinearMap.congr_fun hab ⟨ρ u m, ⟨m, rfl⟩⟩)
            have h2a : ρ a.val (ρ v m) = 0 := by
              change (ρ a.val * ρ v) m = 0
              rw [← map_mul, ← a.mul_idem, mul_assoc, huv, mul_zero, map_zero, LinearMap.zero_apply]
            have h2b : ρ b.val (ρ v m) = 0 := by
              change (ρ b.val * ρ v) m = 0
              rw [← map_mul, ← b.mul_idem, mul_assoc, huv, mul_zero, map_zero, LinearMap.zero_apply]
            calc ρ a.val m = ρ a.val (ρ u m + ρ v m) := by rw [← hm]
              _ = ρ a.val (ρ u m) + ρ a.val (ρ v m) := map_add _ _ _
              _ = ρ b.val (ρ u m) + ρ b.val (ρ v m) := by rw [h1, h2a, h2b]
              _ = ρ b.val (ρ u m + ρ v m) := (map_add _ _ _).symm
              _ = ρ b.val m := by rw [← hm]
          have hIH := ih (Module.finrank K (IdemPiece u)) (hdim_u.symm ▸ hlt)
            (IdemPiece u) rfl hred_u Mu ρu hρu_inj
          refine ⟨hdim_u ▸ hIH.1, fun hEq => ?_⟩
          obtain ⟨w, hw_inj, hw_surj⟩ := hIH.2 (hdim_u.trans hEq)
          refine ⟨w.1, w.2, ?_, ?_⟩
          · intro y hyu hy0
            have h0 : ρu ⟨y, hyu⟩ w = ρu 0 w := by
              apply Subtype.ext
              change ρ y w.1 = ρ 0 w.1
              rw [hy0, map_zero, LinearMap.zero_apply]
            exact congr_arg IdemPiece.val (hw_inj h0)
          · intro m hm
            obtain ⟨a, ha⟩ := hw_surj ⟨m, hm⟩
            exact ⟨a.val, a.mul_idem, congr_arg Subtype.val ha⟩
        have hdisjM : Disjoint (LinearMap.range (ρ e)) (LinearMap.range (ρ e')) := by
          rw [Submodule.disjoint_def]
          rintro m ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
          calc m = ρ e w₁ := hw₁.symm
            _ = ρ (e * e) w₁ := by rw [he_idem]
            _ = ρ e (ρ e w₁) := by rw [map_mul]; rfl
            _ = ρ e (ρ e' w₂) := by rw [hw₁, hw₂]
            _ = ρ (e * e') w₂ := by rw [map_mul]; rfl
            _ = 0 := by rw [hee'_mul, map_zero, LinearMap.zero_apply]
        have hcodisjM : Codisjoint (LinearMap.range (ρ e)) (LinearMap.range (ρ e')) := by
          rw [codisjoint_iff, eq_top_iff]
          intro m _
          have hm : ρ e m + ρ e' m = m := by
            have h1 : ρ (e + e') m = m := by rw [hee'_add, map_one]; rfl
            rw [map_add, LinearMap.add_apply] at h1
            exact h1
          rw [← hm]
          exact Submodule.add_mem_sup ⟨m, rfl⟩ ⟨m, rfl⟩
        have hsumM_split :
            Module.finrank K (LinearMap.range (ρ e)) +
              Module.finrank K (LinearMap.range (ρ e')) = Module.finrank K M :=
          Submodule.finrank_add_eq_of_isCompl ⟨hdisjM, hcodisjM⟩
        have hp1 := hpiece e e' he_idem he'_idem hee'_mul hee'_add hlt_e
        have hp2 := hpiece e' e he'_idem he_idem (by rw [mul_comm, hee'_mul])
          (by rw [add_comm, hee'_add]) hlt_e'
        refine ⟨by omega, fun hEq => ?_⟩
        obtain ⟨w₁, hw₁_mem, hw₁_inj, hw₁_surj⟩ := hp1.2 (by omega)
        obtain ⟨w₂, hw₂_mem, hw₂_inj, hw₂_surj⟩ := hp2.2 (by omega)
        have hw₁_e : ρ e w₁ = w₁ := by
          obtain ⟨m, hm⟩ := hw₁_mem
          rw [← hm]; change (ρ e * ρ e) m = ρ e m; rw [← map_mul, he_idem]
        have hw₁_e' : ρ e' w₁ = 0 := by
          obtain ⟨m, hm⟩ := hw₁_mem
          rw [← hm]; change (ρ e' * ρ e) m = 0; rw [← map_mul, mul_comm, hee'_mul, map_zero]; rfl
        have hw₂_e' : ρ e' w₂ = w₂ := by
          obtain ⟨m, hm⟩ := hw₂_mem
          rw [← hm]; change (ρ e' * ρ e') m = ρ e' m; rw [← map_mul, he'_idem]
        have hw₂_e : ρ e w₂ = 0 := by
          obtain ⟨m, hm⟩ := hw₂_mem
          rw [← hm]; change (ρ e * ρ e') m = 0; rw [← map_mul, hee'_mul, map_zero]; rfl
        refine ⟨w₁ + w₂, ?_, ?_⟩
        · intro y₁ y₂ hy
          dsimp only at hy
          have hdiff : ρ (y₁ - y₂) (w₁ + w₂) = 0 := by
            rw [map_sub, LinearMap.sub_apply, hy, sub_self]
          have h1 : ρ ((y₁ - y₂) * e) w₁ = 0 := by
            have h0 := congr_arg (ρ e) hdiff
            rw [map_zero, map_add, map_add] at h0
            have ha : ρ e (ρ (y₁ - y₂) w₁) = ρ ((y₁ - y₂) * e) w₁ := by
              change (ρ e * ρ (y₁ - y₂)) w₁ = _; rw [← map_mul, mul_comm]
            have hb : ρ e (ρ (y₁ - y₂) w₂) = 0 := by
              change (ρ e * ρ (y₁ - y₂)) w₂ = 0
              rw [← map_mul, mul_comm, map_mul]
              change ρ (y₁ - y₂) (ρ e w₂) = 0
              rw [hw₂_e, map_zero]
            rw [ha, hb, add_zero] at h0
            exact h0
          have h2 : ρ ((y₁ - y₂) * e') w₂ = 0 := by
            have h0 := congr_arg (ρ e') hdiff
            rw [map_zero, map_add, map_add] at h0
            have ha : ρ e' (ρ (y₁ - y₂) w₁) = 0 := by
              change (ρ e' * ρ (y₁ - y₂)) w₁ = 0
              rw [← map_mul, mul_comm, map_mul]
              change ρ (y₁ - y₂) (ρ e' w₁) = 0
              rw [hw₁_e', map_zero]
            have hb : ρ e' (ρ (y₁ - y₂) w₂) = ρ ((y₁ - y₂) * e') w₂ := by
              change (ρ e' * ρ (y₁ - y₂)) w₂ = _; rw [← map_mul, mul_comm]
            rw [ha, hb, zero_add] at h0
            exact h0
          have hy1 : (y₁ - y₂) * e = 0 := hw₁_inj _ (by rw [mul_assoc, he_idem]) h1
          have hy2 : (y₁ - y₂) * e' = 0 := hw₂_inj _ (by rw [mul_assoc, he'_idem]) h2
          apply sub_eq_zero.mp
          calc y₁ - y₂ = (y₁ - y₂) * (e + e') := by rw [hee'_add, mul_one]
            _ = (y₁ - y₂) * e + (y₁ - y₂) * e' := mul_add _ _ _
            _ = 0 := by rw [hy1, hy2, add_zero]
        · intro m
          obtain ⟨y₁, hy₁_idem, hy₁_eq⟩ := hw₁_surj (ρ e m) ⟨m, rfl⟩
          obtain ⟨y₂, hy₂_idem, hy₂_eq⟩ := hw₂_surj (ρ e' m) ⟨m, rfl⟩
          refine ⟨y₁ + y₂, ?_⟩
          have hy₂_w₁ : ρ y₂ w₁ = 0 := by
            rw [← hw₁_e]
            change (ρ y₂ * ρ e) w₁ = 0
            rw [← map_mul, ← hy₂_idem, mul_assoc, mul_comm e' e, hee'_mul, mul_zero, map_zero]
            rfl
          have hy₁_w₂ : ρ y₁ w₂ = 0 := by
            rw [← hw₂_e']
            change (ρ y₁ * ρ e') w₂ = 0
            rw [← map_mul, ← hy₁_idem, mul_assoc, hee'_mul, mul_zero, map_zero]
            rfl
          have hm : ρ e m + ρ e' m = m := by
            have h1 : ρ (e + e') m = m := by rw [hee'_add, map_one]; rfl
            rw [map_add, LinearMap.add_apply] at h1
            exact h1
          dsimp only
          rw [map_add ρ y₁ y₂, LinearMap.add_apply, map_add, map_add, hy₁_eq, hy₂_eq, hy₂_w₁,
            hy₁_w₂, add_zero, zero_add, hm]
      · push_neg at hzd
        have hinv : ∀ r : R, r ≠ 0 → ∃ s : R, s * r = 1 := by
          intro r hr
          have hinj : Function.Injective (LinearMap.mulLeft K r) := by
            intro a b hab
            have h0 : r * (a - b) = 0 := by
              change r * a = r * b at hab
              rw [mul_sub, hab, sub_self]
            exact sub_eq_zero.mp (by_contra fun hne => hzd r hr (a - b) hne h0)
          have hsurj : Function.Surjective (LinearMap.mulLeft K r) :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
          obtain ⟨s, hs⟩ := hsurj 1
          exact ⟨s, by rw [mul_comm]; exact hs⟩
        have hntR : Nontrivial R := Module.finrank_pos_iff.mp hd_pos
        have hρ10 : ρ 1 ≠ ρ 0 := fun h => one_ne_zero (hρ h)
        have hw₀_ex : ∃ w₀ : M, w₀ ≠ 0 := by
          by_contra! hzero
          apply hρ10
          ext m
          simp [hzero m]
        obtain ⟨w₀, hw₀_ne⟩ := hw₀_ex
        let ev : R →ₗ[K] M :=
          { toFun := fun r => ρ r w₀
            map_add' := fun r₁ r₂ => by simp
            map_smul' := fun c r => by simp }
        have hev_inj : Function.Injective ev := by
          intro r₁ r₂ h
          by_contra hne
          have hsub_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
          obtain ⟨s, hs⟩ := hinv (r₁ - r₂) hsub_ne
          have h0 : ρ (r₁ - r₂) w₀ = 0 := by
            rw [map_sub, LinearMap.sub_apply]
            exact sub_eq_zero.mpr h
          have hw0 : w₀ = 0 := by
            calc w₀ = ρ 1 w₀ := by rw [map_one]; rfl
              _ = ρ (s * (r₁ - r₂)) w₀ := by rw [hs]
              _ = ρ s (ρ (r₁ - r₂) w₀) := by rw [map_mul]; rfl
              _ = ρ s 0 := by rw [h0]
              _ = 0 := map_zero _
          exact hw₀_ne hw0
        have hle : Module.finrank K R ≤ Module.finrank K M := by
          have h1 := LinearMap.finrank_range_add_finrank_ker ev
          rw [LinearMap.ker_eq_bot.mpr hev_inj, finrank_bot, add_zero] at h1
          exact h1 ▸ Submodule.finrank_le _
        refine ⟨hle, fun hEq => ?_⟩
        have hev_surj : Function.Surjective ev :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEq).mp hev_inj
        exact ⟨w₀, hev_inj, hev_surj⟩

private noncomputable abbrev commRingOfSubalgebra {K : Type} [Field K] {n : ℕ}
    {W : Submodule K (Fin n → K)} (S : Subalgebra K (W →ₗ[K] W))
    (hScomm : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s) : CommRing S :=
  { (inferInstance : Semiring S) with
    neg := fun x => ⟨-x.1, by rw [← neg_one_smul K x.1]; exact S.smul_mem x.2 (-1)⟩
    sub := fun x y => ⟨x.1 - y.1, by
      have h : x.1 - y.1 = x.1 + (-1 : K) • y.1 := by ext w; simp [sub_eq_add_neg]
      exact h ▸ S.add_mem x.2 (S.smul_mem y.2 (-1))⟩
    sub_eq_add_neg := fun x y => Subtype.ext (sub_eq_add_neg x.1 y.1)
    zsmul := fun z x => ⟨z • x.1, by
      rw [← Int.cast_smul_eq_zsmul K z x.1]
      exact S.smul_mem x.2 (z : K)⟩
    zsmul_zero' := fun x => Subtype.ext (zero_zsmul x.1)
    zsmul_succ' := fun n x => Subtype.ext (by
      change ((n + 1 : ℕ) : ℤ) • x.1 = (n : ℤ) • x.1 + x.1
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    zsmul_neg' := fun n x => Subtype.ext (by
      change Int.negSucc n • x.1 = -(((n + 1 : ℕ) : ℤ) • x.1)
      rw [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
      exact neg_zsmul x.1 ((n : ℤ) + 1))
    neg_add_cancel := fun x => Subtype.ext (neg_add_cancel x.1)
    intCast := fun z => ⟨(z : K) • (1 : W →ₗ[K] W), S.smul_mem S.one_mem (z : K)⟩
    intCast_ofNat := fun n => Subtype.ext (by
      change ((n : ℤ) : K) • (1 : W →ₗ[K] W) = (n : W →ₗ[K] W)
      apply LinearMap.ext; intro w
      simp only [Int.cast_natCast, LinearMap.smul_apply, Module.End.natCast_apply,
        Nat.cast_smul_eq_nsmul]
      rfl)
    intCast_negSucc := fun n => Subtype.ext (by
      change ((Int.negSucc n : ℤ) : K) • (1 : W →ₗ[K] W) = -((n + 1 : ℕ) : W →ₗ[K] W)
      apply LinearMap.ext; intro w
      have hcast : ((Int.negSucc n : ℤ) : K) = -((n + 1 : ℕ) : K) := by
        rw [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
          Nat.cast_add, Nat.cast_one]
      simp only [hcast, LinearMap.smul_apply, LinearMap.neg_apply, Module.End.natCast_apply,
        neg_smul, Nat.cast_smul_eq_nsmul]
      rfl)
    mul_comm := fun x y => Subtype.ext (hScomm x.1 x.2 y.1 y.2) }

set_option maxHeartbeats 800000 in
private theorem completeness_proof (K : Type) [Field K] [NeZero (2 : K)] (n : ℕ) (hn : 5 ≤ n)
    (a : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    Completeness K a := by
  intro V₀ W hcompl hortho hdimV₀ hdimW hnondegW S hScomm hdimS hStrace τ hτadj hu_ex
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  haveI : Module.Finite K S :=
    Module.Finite.of_injective S.val.toLinearMap Subtype.val_injective
  letI : CommRing S := commRingOfSubalgebra S hScomm
  have hB_symm : ∀ x y : Fin n → K, (diagForm a).polarBilin x y = (diagForm a).polarBilin y x :=
    fun x y => QuadraticMap.polar_comm (diagForm a) x y
  have hB_diag : ∀ x : Fin n → K, (diagForm a).polarBilin x x = 2 * diagForm a x := fun x => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  have hS_ext : ∀ s t : S,
      (∀ x y : W, (diagForm a).polarBilin ((s : W →ₗ[K] W) x : Fin n → K) (y : Fin n → K) =
        (diagForm a).polarBilin ((t : W →ₗ[K] W) x : Fin n → K) (y : Fin n → K)) → s = t := by
    intro s t h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hsub : ((s : W →ₗ[K] W) x - (t : W →ₗ[K] W) x : W) = 0 := by
      apply Subtype.ext
      apply hnondegW (((s : W →ₗ[K] W) x - (t : W →ₗ[K] W) x : W) : Fin n → K)
        (((s : W →ₗ[K] W) x - (t : W →ₗ[K] W) x : W).2)
      intro w' hw'
      have h0 := h x ⟨w', hw'⟩
      change (diagForm a).polarBilin (((s : W →ₗ[K] W) x : Fin n → K) - ((t : W →ₗ[K] W) x : Fin n → K)) w' = 0
      rw [map_sub, LinearMap.sub_apply, h0, sub_self]
    exact sub_eq_zero.mp hsub
  have hτ_inv : ∀ s : S, τ (τ s) = s := by
    intro s
    apply hS_ext
    intro x y
    calc (diagForm a).polarBilin ((τ (τ s) : W →ₗ[K] W) x : Fin n → K) (y : Fin n → K)
        = (diagForm a).polarBilin (y : Fin n → K) ((τ (τ s) : W →ₗ[K] W) x : Fin n → K) :=
          hB_symm _ _
      _ = (diagForm a).polarBilin ((τ s : W →ₗ[K] W) y : Fin n → K) (x : Fin n → K) :=
          (hτadj (τ s) y x).symm
      _ = (diagForm a).polarBilin (x : Fin n → K) ((τ s : W →ₗ[K] W) y : Fin n → K) :=
          hB_symm _ _
      _ = (diagForm a).polarBilin ((s : W →ₗ[K] W) x : Fin n → K) (y : Fin n → K) :=
          (hτadj s x y).symm
  have hτ_mul : ∀ s t : S, τ (s * t) = τ s * τ t := by
    intro s t
    apply hS_ext
    intro x y
    calc (diagForm a).polarBilin ((τ (s * t) : W →ₗ[K] W) x : Fin n → K) (y : Fin n → K)
        = (diagForm a).polarBilin (y : Fin n → K) ((τ (s * t) : W →ₗ[K] W) x : Fin n → K) :=
          hB_symm _ _
      _ = (diagForm a).polarBilin (((s * t : S) : W →ₗ[K] W) y : Fin n → K) (x : Fin n → K) :=
          (hτadj (s * t) y x).symm
      _ = (diagForm a).polarBilin ((s : W →ₗ[K] W) ((t : W →ₗ[K] W) y) : Fin n → K) (x : Fin n → K) :=
          rfl
      _ = (diagForm a).polarBilin ((t : W →ₗ[K] W) y : Fin n → K) ((τ s : W →ₗ[K] W) x : Fin n → K) :=
          hτadj s ((t : W →ₗ[K] W) y) x
      _ = (diagForm a).polarBilin (y : Fin n → K) ((τ t : W →ₗ[K] W) ((τ s : W →ₗ[K] W) x) : Fin n → K) :=
          hτadj t y ((τ s : W →ₗ[K] W) x)
      _ = (diagForm a).polarBilin (y : Fin n → K) (((τ t * τ s : S) : W →ₗ[K] W) x : Fin n → K) :=
          rfl
      _ = (diagForm a).polarBilin (((τ s * τ t : S) : W →ₗ[K] W) x : Fin n → K) (y : Fin n → K) := by
          rw [mul_comm (τ t) (τ s), hB_symm]
  have hτ_one : τ 1 = 1 := by
    apply hS_ext
    intro x y
    calc (diagForm a).polarBilin ((τ 1 : W →ₗ[K] W) x : Fin n → K) (y : Fin n → K)
        = (diagForm a).polarBilin (y : Fin n → K) ((τ 1 : W →ₗ[K] W) x : Fin n → K) :=
          hB_symm _ _
      _ = (diagForm a).polarBilin (((1 : S) : W →ₗ[K] W) y : Fin n → K) (x : Fin n → K) :=
          (hτadj 1 y x).symm
      _ = (diagForm a).polarBilin (y : Fin n → K) (x : Fin n → K) := rfl
      _ = (diagForm a).polarBilin (((1 : S) : W →ₗ[K] W) x : Fin n → K) (y : Fin n → K) :=
          hB_symm _ _
  have hτ_commutes : ∀ c : K, τ (algebraMap K S c) = algebraMap K S c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hτ_one]
  let τAlg : S ≃ₐ[K] S :=
    { toFun := τ
      invFun := τ
      left_inv := hτ_inv
      right_inv := hτ_inv
      map_mul' := hτ_mul
      map_add' := τ.map_add
      commutes' := hτ_commutes }
  have hSred : ∀ s : S, s * s = 0 → s = 0 := by
    intro s hs
    apply hStrace
    intro t
    have hnil : IsNilpotent (LinearMap.mulLeft K (s * t)) := by
      refine ⟨2, ?_⟩
      rw [LinearMap.pow_mulLeft]
      have h0 : (s * t) ^ 2 = 0 := by
        calc (s * t) ^ 2 = (s * s) * (t * t) := by ring
          _ = 0 * (t * t) := by rw [hs]
          _ = 0 := zero_mul _
      rw [h0]
      apply LinearMap.ext
      intro z
      simp
    exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hnil)
  obtain ⟨w₀, hw₀_bij⟩ :=
    (exists_cyclic_vector_of_reduced K (Module.finrank K S) S rfl hSred W S.val
      Subtype.val_injective).2 (hdimS.trans hdimW.symm)
  let φLin : S →ₗ[K] W :=
    { toFun := fun s => (s : W →ₗ[K] W) w₀
      map_add' := fun s t => by simp
      map_smul' := fun c s => by simp }
  let φ : S ≃ₗ[K] W := LinearEquiv.ofBijective φLin hw₀_bij
  have hφ_mul : ∀ s t : S, φ (s * t) = (s : W →ₗ[K] W) (φ t) := fun s t => rfl
  let trForm : S →ₗ[K] (S →ₗ[K] K) :=
    { toFun := fun x =>
        { toFun := fun y => Algebra.trace K S (x * y)
          map_add' := fun y z => by rw [mul_add, map_add]
          map_smul' := fun c y => by
            rw [mul_smul_comm, map_smul, RingHom.id_apply] }
      map_add' := fun x₁ x₂ => by
        ext y
        simp [add_mul]
      map_smul' := fun c x => by
        ext y
        simp [smul_mul_assoc] }
  have htrForm_inj : Function.Injective trForm := by
    intro x₁ x₂ h
    apply sub_eq_zero.mp
    apply hStrace
    intro y
    have hy : trForm x₁ y = trForm x₂ y := LinearMap.congr_fun h y
    rw [← algebra_trace_eq_mulLeft, sub_mul, map_sub]
    exact sub_eq_zero.mpr hy
  let bS := Module.finBasis K S
  haveI : Module.Finite K (S →ₗ[K] K) := Module.Finite.of_basis bS.dualBasis
  have hdimDual : Module.finrank K S = Module.finrank K (S →ₗ[K] K) := bS.toDualEquiv.finrank_eq
  have htrForm_surj : Function.Surjective trForm :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimDual).mp htrForm_inj
  let ell : S →ₗ[K] K :=
    { toFun := fun s => (2 : K)⁻¹ * (diagForm a).polarBilin (φ s : Fin n → K) (φ 1 : Fin n → K)
      map_add' := fun s t => by
        simp only [map_add, Submodule.coe_add, LinearMap.add_apply, mul_add]
      map_smul' := fun c s => by
        simp only [map_smul, Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  obtain ⟨lam, hlam_eq⟩ := htrForm_surj ell
  have hlam_tr : ∀ s : S, LinearMap.trace K S (LinearMap.mulLeft K (lam * s)) =
      (2 : K)⁻¹ * (diagForm a).polarBilin (φ s : Fin n → K) (φ 1 : Fin n → K) := fun s => by
    rw [← algebra_trace_eq_mulLeft]
    exact LinearMap.congr_fun hlam_eq s
  have hB_eq : ∀ s t : S,
      (diagForm a).polarBilin (φ s : Fin n → K) (φ t : Fin n → K) =
        2 * LinearMap.trace K S (LinearMap.mulLeft K (lam * (s * τAlg t))) := by
    intro s t
    have h1 : (diagForm a).polarBilin (φ s : Fin n → K) (φ t : Fin n → K) =
        (diagForm a).polarBilin (φ (s * τAlg t) : Fin n → K) (φ 1 : Fin n → K) := by
      calc (diagForm a).polarBilin (φ s : Fin n → K) (φ t : Fin n → K)
          = (diagForm a).polarBilin (φ s : Fin n → K) (((t : S) : W →ₗ[K] W) (φ 1) : Fin n → K) := by
            rw [← hφ_mul t 1, mul_one]
        _ = (diagForm a).polarBilin (φ s : Fin n → K) (((τ (τ t) : S) : W →ₗ[K] W) (φ 1) : Fin n → K) := by
            rw [hτ_inv t]
        _ = (diagForm a).polarBilin (((τ t : S) : W →ₗ[K] W) (φ s) : Fin n → K) (φ 1 : Fin n → K) :=
            (hτadj (τ t) (φ s) (φ 1)).symm
        _ = (diagForm a).polarBilin (φ (τAlg t * s) : Fin n → K) (φ 1 : Fin n → K) := by
            rw [← hφ_mul (τ t) s]
            rfl
        _ = (diagForm a).polarBilin (φ (s * τAlg t) : Fin n → K) (φ 1 : Fin n → K) := by
            rw [mul_comm]
    rw [h1, hlam_tr (s * τAlg t), ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hq_eq : ∀ s : S,
      diagForm a (φ s : Fin n → K) =
        LinearMap.trace K S (LinearMap.mulLeft K (lam * (s * τAlg s))) := by
    intro s
    apply mul_left_cancel₀ h2
    rw [← hB_diag (φ s : Fin n → K)]
    exact hB_eq s s
  have hτ_lam : τAlg lam = lam := by
    apply sub_eq_zero.mp
    apply hStrace
    intro y
    rw [← algebra_trace_eq_mulLeft, sub_mul, map_sub]
    apply sub_eq_zero.mpr
    have htr_inv : Algebra.trace K S (τAlg lam * y) = Algebra.trace K S (lam * τAlg y) := by
      rw [← Algebra.trace_eq_of_algEquiv τAlg (lam * τAlg y)]
      congr 1
      rw [map_mul]
      exact congr_arg (τAlg lam * ·) (hτ_inv y).symm
    have htr_eq : Algebra.trace K S (lam * τAlg y) = Algebra.trace K S (lam * y) := by
      rw [algebra_trace_eq_mulLeft, algebra_trace_eq_mulLeft]
      apply mul_left_cancel₀ h2
      calc 2 * LinearMap.trace K S (LinearMap.mulLeft K (lam * τAlg y))
          = 2 * LinearMap.trace K S (LinearMap.mulLeft K (lam * (1 * τAlg y))) := by rw [one_mul]
        _ = (diagForm a).polarBilin (φ 1 : Fin n → K) (φ y : Fin n → K) := (hB_eq 1 y).symm
        _ = (diagForm a).polarBilin (φ y : Fin n → K) (φ 1 : Fin n → K) := hB_symm _ _
        _ = 2 * LinearMap.trace K S (LinearMap.mulLeft K (lam * (y * τAlg 1))) := hB_eq y 1
        _ = 2 * LinearMap.trace K S (LinearMap.mulLeft K (lam * y)) := by
            rw [show τAlg 1 = 1 from hτ_one, mul_one]
    exact htr_inv.trans htr_eq
  have hlam_unit : ∃ mu : S, lam * mu = 1 := by
    have hinj : Function.Injective (LinearMap.mulLeft K lam) := by
      intro s₁ s₂ h
      have h0 : lam * (s₁ - s₂) = 0 := by
        change lam * s₁ = lam * s₂ at h
        rw [mul_sub, h, sub_self]
      have hφ0 : φ (s₁ - s₂) = 0 := by
        apply Subtype.ext
        apply hnondegW (φ (s₁ - s₂) : Fin n → K) (φ (s₁ - s₂)).2
        intro w' hw'
        let t : S := φ.symm ⟨w', hw'⟩
        have ht : (φ t : Fin n → K) = w' := congr_arg Subtype.val (φ.apply_symm_apply ⟨w', hw'⟩)
        rw [← ht, hB_eq (s₁ - s₂) t, ← algebra_trace_eq_mulLeft, ← mul_assoc, h0, zero_mul,
          map_zero, mul_zero]
      exact sub_eq_zero.mp (φ.injective (hφ0.trans (map_zero φ).symm))
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj 1
  obtain ⟨mu, hlam_mu⟩ := hlam_unit
  let lamUnit : Sˣ := ⟨lam, mu, hlam_mu, by rw [mul_comm, hlam_mu]⟩
  obtain ⟨u, ⟨v, huv⟩, hu_anti⟩ := hu_ex
  let uUnit : Sˣ := ⟨u, v, huv, by rw [mul_comm, huv]⟩
  have hu_neg : τAlg (uUnit : S) = -(uUnit : S) := eq_neg_of_add_eq_zero_left hu_anti
  have hetS : IsEtaleTrace K S := fun s hs =>
    hStrace s (fun t => by rw [← algebra_trace_eq_mulLeft]; exact hs t)
  have hSound := soundness_proof K (n / 2) S hdimS hetS τAlg hτ_inv ⟨uUnit, hu_neg⟩ lamUnit hτ_lam
  have hqS_eq : ∀ s : S, diagForm a (φ s : Fin n → K) =
      weilQuadForm K S τAlg (lamUnit : S) s := fun s => by
    rw [hq_eq s, ← algebra_trace_eq_mulLeft]
    rfl
  refine ⟨τAlg, lam, φ, fun _ => rfl, hτ_inv, ⟨mu, hlam_mu⟩, hτ_lam, hq_eq, hφ_mul, ?_, ?_⟩
  · intro s
    have hs_conj : (s : W →ₗ[K] W) =
        (φ : S →ₗ[K] W) ∘ₗ LinearMap.mulLeft K s ∘ₗ (φ.symm : W →ₗ[K] S) := by
      apply LinearMap.ext
      intro w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply]
      rw [hφ_mul s (φ.symm w), φ.apply_symm_apply]
    have hdet_eq : LinearMap.det (s : W →ₗ[K] W) = LinearMap.det (LinearMap.mulLeft K s) := by
      rw [hs_conj, LinearMap.det_conj]
    have hq_iff : (∀ w : W, diagForm a ((s : W →ₗ[K] W) w : Fin n → K) = diagForm a (w : Fin n → K)) ↔
        (∀ x : S, weilQuadForm K S τAlg (lamUnit : S) (LinearMap.mulLeft K s x) =
          weilQuadForm K S τAlg (lamUnit : S) x) := by
      constructor
      · intro h x
        rw [← hqS_eq, ← hqS_eq, LinearMap.mulLeft_apply, hφ_mul s x]
        exact h (φ x)
      · intro h w
        let x : S := φ.symm w
        have hx : φ x = w := φ.apply_symm_apply w
        rw [← hx, ← hφ_mul s x, hqS_eq, hqS_eq]
        exact h x
    constructor
    · rintro ⟨hq_s, _⟩
      have hg_in : LinearMap.mulLeft K s ∈ normOneTorus (K := K) τAlg := by
        apply hSound.2.2.2 (LinearMap.mulLeft K s) (hq_iff.mp hq_s)
        intro b
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
        ring
      obtain ⟨t, ht, hst⟩ := hg_in
      have heq : s = t := by
        have h1 := LinearMap.congr_fun hst 1
        simp only [LinearMap.mulLeft_apply, mul_one] at h1
        exact h1
      rw [heq]
      exact ht
    · intro hs_norm
      have hmem : LinearMap.mulLeft K s ∈ normOneTorus (K := K) τAlg := ⟨s, hs_norm, rfl⟩
      have hres := hSound.2.1 (LinearMap.mulLeft K s) hmem
      exact ⟨hq_iff.mpr hres.1, hdet_eq.trans hres.2⟩
  · intro hr
    have hV₀1 : Module.finrank K V₀ = 1 := hdimV₀.trans hr
    obtain ⟨v₀, hv₀_ne⟩ : ∃ v₀ : V₀, v₀ ≠ 0 :=
      Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hV₀1]; norm_num)
    let ψLin : K →ₗ[K] V₀ :=
      { toFun := fun z => z • v₀
        map_add' := fun z₁ z₂ => add_smul z₁ z₂ v₀
        map_smul' := fun c z => by simp [smul_smul] }
    have hψ_inj : Function.Injective ψLin := by
      intro z₁ z₂ h
      have h0 : (z₁ - z₂) • v₀ = 0 := by
        have h' : z₁ • (v₀ : Fin n → K) = z₂ • (v₀ : Fin n → K) := congr_arg Subtype.val h
        apply Subtype.ext
        change (z₁ - z₂) • (v₀ : Fin n → K) = 0
        rw [sub_smul, h', sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv₀_ne)
    have hψ_dim : Module.finrank K K = Module.finrank K V₀ := by
      rw [Module.finrank_self, hV₀1]
    let ψ : K ≃ₗ[K] V₀ := LinearMap.linearEquivOfInjective ψLin hψ_inj hψ_dim
    have hdiag_polar : ∀ x y : Fin n → K,
        (diagForm a).polarBilin x y = ∑ i : Fin n, 2 * a i * x i * y i := by
      intro x y
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      simp only [diagForm, QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hdiag_single : ∀ (x : Fin n → K) (j : Fin n),
        (diagForm a).polarBilin x (Pi.single j 1) = 2 * a j * x j := by
      intro x j
      rw [hdiag_polar, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    have hqv₀_ne : diagForm a (v₀ : Fin n → K) ≠ 0 := by
      intro hq0
      have hBv₀ : (diagForm a).polarBilin (v₀ : Fin n → K) (v₀ : Fin n → K) = 0 := by
        rw [hB_diag, hq0, mul_zero]
      have hBall : ∀ x : Fin n → K, (diagForm a).polarBilin (v₀ : Fin n → K) x = 0 := by
        intro x
        have hxmem : x ∈ V₀ ⊔ W := by
          rw [hcompl.codisjoint.eq_top]
          trivial
        obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp hxmem
        let c : K := ψ.symm ⟨v, hv⟩
        have hv_eq : v = c • (v₀ : Fin n → K) :=
          (congr_arg Subtype.val (ψ.apply_symm_apply ⟨v, hv⟩)).symm
        rw [← hvw, map_add, hv_eq, map_smul, smul_eq_mul, hBv₀, mul_zero,
          hortho (v₀ : Fin n → K) v₀.2 w hw, add_zero]
      have hv₀_val : (v₀ : Fin n → K) = 0 := by
        ext j
        have hj := hBall (Pi.single j 1)
        rw [hdiag_single] at hj
        have h2a : 2 * a j ≠ 0 := mul_ne_zero h2 (ha j)
        exact (mul_eq_zero.mp hj).resolve_left h2a
      exact hv₀_ne (Subtype.ext hv₀_val)
    refine ⟨diagForm a (v₀ : Fin n → K), ψ, hqv₀_ne, fun z => ?_⟩
    change diagForm a (z • (v₀ : Fin n → K)) = diagForm a (v₀ : Fin n → K) * z ^ 2
    rw [(diagForm a).map_smul, smul_eq_mul]
    ring

end OMA.S_mo_489842_Proof

theorem OMA.solution : type_of% @OMA.S_mo_489842.main :=
  fun K _ _ n hn a ha =>
    ⟨OMA.S_mo_489842_Proof.soundness_proof K (n / 2),
     OMA.S_mo_489842_Proof.completeness_proof K n hn a ha⟩
