import Target

open MeasureTheory Set Finset

private lemma volume_preimage_shear_snd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {k : ℕ} (f : α → (Fin k → ℝ)) (hf : Measurable f)
    (T : Set (α × (Fin k → ℝ))) (hT : MeasurableSet T) :
    (μ.prod (volume : Measure (Fin k → ℝ)))
      ((fun p : α × (Fin k → ℝ) => (p.1, p.2 + f p.1)) ⁻¹' T) =
    (μ.prod (volume : Measure (Fin k → ℝ))) T := by
  have hmeas : Measurable (fun p : α × (Fin k → ℝ) => (p.1, p.2 + f p.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hf.comp measurable_fst))
  rw [Measure.prod_apply (hT.preimage hmeas), Measure.prod_apply hT]
  congr 1
  ext a
  have hpre : Prod.mk a ⁻¹' ((fun p : α × (Fin k → ℝ) => (p.1, p.2 + f p.1)) ⁻¹' T) =
      (fun v => v + f a) ⁻¹' (Prod.mk a ⁻¹' T) := rfl
  rw [hpre, MeasureTheory.measure_preimage_add_right]

private lemma volume_preimage_shear_fst {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SigmaFinite ν] (g : β → ℝ) (hg : Measurable g)
    (T : Set (ℝ × β)) (hT : MeasurableSet T) :
    ((volume : Measure ℝ).prod ν)
      ((fun p : ℝ × β => (p.1 + g p.2, p.2)) ⁻¹' T) =
    ((volume : Measure ℝ).prod ν) T := by
  have hmeas : Measurable (fun p : ℝ × β => (p.1 + g p.2, p.2)) :=
    (measurable_fst.add (hg.comp measurable_snd)).prodMk measurable_snd
  rw [Measure.prod_apply_symm (hT.preimage hmeas), Measure.prod_apply_symm hT]
  congr 1
  ext b
  have hpre : (fun x => (x, b)) ⁻¹' ((fun p : ℝ × β => (p.1 + g p.2, p.2)) ⁻¹' T) =
      (fun x => x + g b) ⁻¹' ((fun x => (x, b)) ⁻¹' T) := rfl
  rw [hpre, MeasureTheory.measure_preimage_add_right]

private lemma volume_preimage_scale_fst {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SigmaFinite ν] (c : ℝ) (hc : c ≠ 0)
    (T : Set (ℝ × β)) (hT : MeasurableSet T) :
    ((volume : Measure ℝ).prod ν)
      ((fun p : ℝ × β => (c * p.1, p.2)) ⁻¹' T) =
    ENNReal.ofReal |c|⁻¹ * ((volume : Measure ℝ).prod ν) T := by
  have hmeas : Measurable (fun p : ℝ × β => (c * p.1, p.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  rw [Measure.prod_apply_symm (hT.preimage hmeas), Measure.prod_apply_symm hT,
    ← lintegral_const_mul' _ _ (by simp)]
  congr 1
  ext b
  have hpre : (fun x => (x, b)) ⁻¹' ((fun p : ℝ × β => (c * p.1, p.2)) ⁻¹' T) =
      (fun x => c * x) ⁻¹' ((fun x => (x, b)) ⁻¹' T) := rfl
  rw [hpre, Real.volume_preimage_mul_left hc, abs_inv]

private lemma measurableSet_simplex_fiber (k : ℕ) (a b : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurableSet
      {p : ℝ × (Fin k → ℝ) | a ≤ p.1 ∧ p.1 ≤ b ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.2 i) ≤ f p.1} := by
  have h1 : MeasurableSet {p : ℝ × (Fin k → ℝ) | a ≤ p.1} :=
    measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.1 ≤ b} :=
    measurableSet_le measurable_fst measurable_const
  have h3 : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∀ i : Fin k, 0 ≤ p.2 i} := by
    have : {p : ℝ × (Fin k → ℝ) | ∀ i : Fin k, 0 ≤ p.2 i} =
        ⋂ i : Fin k, {p : ℝ × (Fin k → ℝ) | 0 ≤ p.2 i} := by ext p; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
  have h4 : MeasurableSet {p : ℝ × (Fin k → ℝ) | (∑ i : Fin k, p.2 i) ≤ f p.1} :=
    measurableSet_le
      (Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).comp measurable_snd)
      (hf.comp measurable_fst)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma integral_linear_pow (k : ℕ) (a b c₀ c₁ : ℝ) (hc₁ : c₁ ≠ 0) :
    ∫ t in a..b, (c₀ + c₁ * t) ^ k / (Nat.factorial k : ℝ) =
      ((c₀ + c₁ * b) ^ (k + 1) - (c₀ + c₁ * a) ^ (k + 1)) /
        (c₁ * (Nat.factorial (k + 1) : ℝ)) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (c₀ + c₁ * x) ^ (k + 1) / (c₁ * (Nat.factorial (k + 1) : ℝ)))
        ((c₀ + c₁ * t) ^ k / (Nat.factorial k : ℝ)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => c₀ + c₁ * x) c₁ t := by
      have hmul : HasDerivAt (fun x : ℝ => c₁ * x) c₁ t := by
        have h := HasDerivAt.const_mul c₁ (hasDerivAt_id t)
        rw [mul_one] at h
        exact h
      have hadd := (hasDerivAt_const t c₀).add hmul
      rw [zero_add] at hadd
      exact hadd
    have h2 : HasDerivAt (fun x : ℝ => (c₀ + c₁ * x) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (c₀ + c₁ * t) ^ k * c₁) t :=
      HasDerivAt.pow h1 (k + 1)
    have h3 : HasDerivAt
        (fun x : ℝ => (c₀ + c₁ * x) ^ (k + 1) / (c₁ * (Nat.factorial (k + 1) : ℝ)))
        ((((k + 1 : ℕ) : ℝ) * (c₀ + c₁ * t) ^ k * c₁) / (c₁ * (Nat.factorial (k + 1) : ℝ))) t :=
      HasDerivAt.div_const h2 (c₁ * (Nat.factorial (k + 1) : ℝ))
    convert h3 using 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hc₁, hk1]
  have hint : IntervalIntegrable (fun t : ℝ => (c₀ + c₁ * t) ^ k / (Nat.factorial k : ℝ)) volume a b :=
    (((continuous_const.add (continuous_const.mul continuous_id)).pow k).div_const _).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma volume_stdSimplex (k : ℕ) :
    ∀ R : ℝ, 0 ≤ R →
      volume {v : Fin k → ℝ | (∀ i, 0 ≤ v i) ∧ (∑ i, v i) ≤ R} =
        ENNReal.ofReal (R ^ k / (Nat.factorial k : ℝ)) := by
  induction k with
  | zero =>
    intro R hR
    have hset : {v : Fin 0 → ℝ | (∀ i, 0 ≤ v i) ∧ (∑ i, v i) ≤ R} = Set.univ := by
      ext v; simp [hR]
    rw [hset]
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ = _
    rw [Measure.pi_univ]
    simp
  | succ k ih =>
    intro R hR
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
    let S : Set (Fin (k + 1) → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ (∑ i, v i) ≤ R}
    let T : Set (ℝ × (Fin k → ℝ)) :=
      {p | 0 ≤ p.1 ∧ p.1 ≤ R ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.2 i) ≤ R + (-1) * p.1}
    have hpre : e ⁻¹' T = S := by
      ext v
      simp only [Set.mem_preimage, T, S, Set.mem_ofPred_eq]
      have he1 : (e v).1 = v (Fin.last k) := rfl
      have he2 : ∀ i : Fin k, (e v).2 i = v ((Fin.last k).succAbove i) := fun _ => rfl
      rw [he1]
      simp_rw [he2]
      have hsum : (∑ i : Fin (k + 1), v i) =
          v (Fin.last k) + ∑ i : Fin k, v ((Fin.last k).succAbove i) := by
        rw [Fin.sum_univ_succAbove _ (Fin.last k)]
      constructor
      · rintro ⟨ht0, _, hv0, hvsum⟩
        refine ⟨?_, ?_⟩
        · intro i
          by_cases hi : i = Fin.last k
          · subst hi; exact ht0
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            exact hv0 j
        · rw [hsum]; linarith
      · rintro ⟨hv0, hvsum⟩
        have ht0 : 0 ≤ v (Fin.last k) := hv0 (Fin.last k)
        have hv0' : ∀ i : Fin k, 0 ≤ v ((Fin.last k).succAbove i) := fun i => hv0 _
        have hsum_nonneg : 0 ≤ ∑ i : Fin k, v ((Fin.last k).succAbove i) :=
          Finset.sum_nonneg (fun i _ => hv0' i)
        refine ⟨ht0, ?_, hv0', ?_⟩
        · rw [hsum] at hvsum; linarith
        · rw [hsum] at hvsum; linarith
    have hvol : volume S = volume T := by
      rw [← hpre, hmp.measure_preimage_equiv]
    rw [hvol]
    have hTmeas : MeasurableSet T :=
      measurableSet_simplex_fiber k 0 R (fun t => R + (-1) * t)
        (measurable_const.add (measurable_const.mul measurable_id))
    rw [Measure.volume_eq_prod, Measure.prod_apply hTmeas]
    have hsec : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' T) =
          (Set.Icc 0 R).indicator
            (fun t => ENNReal.ofReal ((R + (-1) * t) ^ k / (Nat.factorial k : ℝ))) t := by
      intro t
      by_cases ht : t ∈ Set.Icc 0 R
      · rw [Set.indicator_of_mem ht]
        have hpre_t : Prod.mk t ⁻¹' T =
            {v : Fin k → ℝ | (∀ i, 0 ≤ v i) ∧ (∑ i, v i) ≤ R + (-1) * t} := by
          ext v; simp [T, ht.1, ht.2]
        rw [hpre_t, ih (R + (-1) * t) (by linarith [ht.2])]
      · rw [Set.indicator_of_notMem ht]
        have hpre_t : Prod.mk t ⁻¹' T = ∅ := by
          ext v
          simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; exact ht ⟨h.1, h.2.1⟩
        rw [hpre_t, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Icc]
    have hcont : ContinuousOn (fun t : ℝ => (R + (-1) * t) ^ k / (Nat.factorial k : ℝ)) (Set.Icc 0 R) :=
      (((continuous_const.add (continuous_const.mul continuous_id)).pow k).div_const _).continuousOn
    have hint : IntegrableOn (fun t : ℝ => (R + (-1) * t) ^ k / (Nat.factorial k : ℝ)) (Set.Icc 0 R) volume :=
      hcont.integrableOn_Icc
    have hnn : ∀ t ∈ Set.Icc 0 R, 0 ≤ (R + (-1) * t) ^ k / (Nat.factorial k : ℝ) := fun t ht =>
      div_nonneg (pow_nonneg (by linarith [ht.2]) k) (Nat.cast_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Icc hnn)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]
    rw [integral_linear_pow k 0 R R (-1) (by norm_num)]
    congr 1
    ring

private lemma volume_fiber_simplex (k : ℕ) (a b : ℝ) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf_cont : Continuous f) (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    volume {p : ℝ × (Fin k → ℝ) |
        a ≤ p.1 ∧ p.1 ≤ b ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.2 i) ≤ f p.1} =
      ENNReal.ofReal (∫ t in a..b, (f t) ^ k / (Nat.factorial k : ℝ)) := by
  let T : Set (ℝ × (Fin k → ℝ)) :=
    {p | a ≤ p.1 ∧ p.1 ≤ b ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.2 i) ≤ f p.1}
  have hTmeas : MeasurableSet T := measurableSet_simplex_fiber k a b f hf_cont.measurable
  rw [Measure.volume_eq_prod, Measure.prod_apply hTmeas]
  have hsec : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' T) =
        (Set.Icc a b).indicator (fun t => ENNReal.ofReal ((f t) ^ k / (Nat.factorial k : ℝ))) t := by
    intro t
    by_cases ht : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem ht]
      have hpre_t : Prod.mk t ⁻¹' T =
          {v : Fin k → ℝ | (∀ i, 0 ≤ v i) ∧ (∑ i, v i) ≤ f t} := by
        ext v; simp [T, ht.1, ht.2]
      rw [hpre_t, volume_stdSimplex k (f t) (hf_nn t ht)]
    · rw [Set.indicator_of_notMem ht]
      have hpre_t : Prod.mk t ⁻¹' T = ∅ := by
        ext v
        simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact ht ⟨h.1, h.2.1⟩
      rw [hpre_t, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc]
  have hcont : ContinuousOn (fun t : ℝ => (f t) ^ k / (Nat.factorial k : ℝ)) (Set.Icc a b) :=
    ((hf_cont.pow k).div_const _).continuousOn
  have hint : IntegrableOn (fun t : ℝ => (f t) ^ k / (Nat.factorial k : ℝ)) (Set.Icc a b) volume :=
    hcont.integrableOn_Icc
  have hnn : ∀ t ∈ Set.Icc a b, 0 ≤ (f t) ^ k / (Nat.factorial k : ℝ) := fun t ht =>
    div_nonneg (pow_nonneg (hf_nn t ht) k) (Nat.cast_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Icc hnn)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma volume_channel_aux (d n : ℕ) (hd : 2 ≤ d) (m : ℝ) (hm : 0 < m)
    (hmn : (n : ℝ) + m = (d : ℝ) + 1) :
    let D : ℝ := d
    let lb : ℝ := -1 / (D - 1)
    let R : Set (ℝ × (Fin n → ℝ)) :=
      {p | lb ≤ (∑ i, p.2 i) + m * p.1 ∧
        (∀ i, (∑ j, p.2 j) + m * p.1 ≤ 1 + D * p.2 i) ∧
        (∑ j, p.2 j) + m * p.1 ≤ 1 + D * p.1}
    (volume R).toReal =
      D / (m * (Nat.factorial (n + 1) : ℝ)) * (D / (D - 1)) ^ (n + 1) := by
  intro D lb R
  have hDpos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hDm1pos : (0 : ℝ) < D - 1 := by
    have : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
    linarith
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hDm1ne : D - 1 ≠ 0 := ne_of_gt hDm1pos
  have hmne : m ≠ 0 := ne_of_gt hm
  let f : ℝ → ℝ := fun s => (D + 1) / D + (-1 / D) * s
  let T : Set (ℝ × (Fin n → ℝ)) :=
    {q | lb ≤ q.1 ∧ q.1 ≤ D + 1 ∧ (∀ i, 0 ≤ q.2 i) ∧ (∑ i, q.2 i) ≤ f q.1}
  have hf_cont : Continuous f :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hTmeas : MeasurableSet T := measurableSet_simplex_fiber n lb (D + 1) f hf_cont.measurable
  -- Map R -> T via:
  -- step 1: (t, x) ↦ (m * t, x) [scale_fst m]
  -- step 2: (s', x) ↦ (s' + ∑ x, x) [shear_fst (∑ x)]
  -- step 3: (s, x) ↦ (s, x + fun _ => (1 - s) / D) [shear_snd]
  let g1 : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => (m * p.1, p.2)
  let g2 : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => (p.1 + ∑ i, p.2 i, p.2)
  let g3 : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => (p.1, p.2 + fun _ => (1 - p.1) / D)
  have hpre : g1 ⁻¹' (g2 ⁻¹' (g3 ⁻¹' T)) = R := by
    ext ⟨t, x⟩
    simp only [Set.mem_preimage, g1, g2, g3, T, R, Set.mem_ofPred_eq, Pi.add_apply, f]
    set s := m * t + ∑ i, x i
    have hs_eq : (∑ i, x i) + m * t = s := by ring
    rw [hs_eq]
    have hsum_u : (∑ i : Fin n, (x i + (1 - s) / D)) = (∑ i, x i) + (n : ℝ) * ((1 - s) / D) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_u]
    constructor
    · rintro ⟨hlb, _, hu0, husum⟩
      refine ⟨hlb, fun i => ?_, ?_⟩
      · have hi := hu0 i
        have := mul_nonneg (le_of_lt hDpos) hi
        have hmul : D * (x i + (1 - s) / D) = D * x i + (1 - s) := by field_simp [hDne]
        linarith
      · have h1 : D * ((∑ i, x i) + (n : ℝ) * ((1 - s) / D)) ≤
            D * ((D + 1) / D + -1 / D * s) :=
          mul_le_mul_of_nonneg_left husum (le_of_lt hDpos)
        have hL : D * ((∑ i, x i) + (n : ℝ) * ((1 - s) / D)) =
            D * (∑ i, x i) + (n : ℝ) * (1 - s) := by field_simp [hDne]
        have hR : D * ((D + 1) / D + -1 / D * s) = D + 1 - s := by field_simp [hDne]; ring
        have h2 : D * (∑ i, x i) + (n : ℝ) * (1 - s) ≤ D + 1 - s := by linarith
        have h3 : D * (s - m * t) + (n : ℝ) * (1 - s) ≤ D + 1 - s := by
          have : ∑ i, x i = s - m * t := by dsimp [s]; ring
          rwa [← this]
        have h4 : m * s ≤ m * (1 + D * t) := by
          have hmn' : (n : ℝ) + m = D + 1 := hmn; nlinarith [hmn']
        exact le_of_mul_le_mul_left h4 hm
    · rintro ⟨hlb, hxi, ht⟩
      have hu0 : ∀ i : Fin n, 0 ≤ x i + (1 - s) / D := by
        intro i
        have := hxi i
        have h1 : 0 ≤ D * x i + (1 - s) := by linarith
        have h2 : x i + (1 - s) / D = (D * x i + (1 - s)) / D := by field_simp [hDne]
        rw [h2]
        exact div_nonneg h1 (le_of_lt hDpos)
      have husum : (∑ i, x i) + (n : ℝ) * ((1 - s) / D) ≤ (D + 1) / D + -1 / D * s := by
        have h4 : m * s ≤ m * (1 + D * t) := mul_le_mul_of_nonneg_left ht (le_of_lt hm)
        have h3 : D * (∑ i, x i) + (n : ℝ) * (1 - s) ≤ D + 1 - s := by
          have hsum_eq : ∑ i, x i = s - m * t := by dsimp [s]; ring
          have hmn' : (n : ℝ) + m = D + 1 := hmn
          have hident : D * (∑ i, x i) + (n : ℝ) * (1 - s) =
              D + 1 - s + (m * s - m * (1 + D * t)) := by
            rw [hsum_eq]; linear_combination (1 - s) * hmn'
          linarith
        have hL : (∑ i, x i) + (n : ℝ) * ((1 - s) / D) =
            (D * (∑ i, x i) + (n : ℝ) * (1 - s)) / D := by field_simp [hDne]
        have hR : (D + 1) / D + -1 / D * s = (D + 1 - s) / D := by field_simp [hDne]; ring
        rw [hL, hR]
        exact div_le_div_of_nonneg_right h3 (le_of_lt hDpos)
      have hsum_nn : 0 ≤ (∑ i, x i) + (n : ℝ) * ((1 - s) / D) := by
        rw [← hsum_u]
        exact Finset.sum_nonneg (fun i _ => hu0 i)
      have hs_ub : s ≤ D + 1 := by
        have : 0 ≤ (D + 1) / D + -1 / D * s := le_trans hsum_nn husum
        have hmul : 0 ≤ D * ((D + 1) / D + -1 / D * s) := mul_nonneg (le_of_lt hDpos) this
        have hR : D * ((D + 1) / D + -1 / D * s) = D + 1 - s := by field_simp [hDne]; ring
        linarith
      exact ⟨hlb, hs_ub, hu0, husum⟩
  have hg3_meas : Measurable (fun s : ℝ => (fun _ : Fin n => (1 - s) / D)) :=
    Measurable.of_eval fun _ => (measurable_const.sub measurable_id).div_const D
  have hg2_meas : Measurable (fun x : Fin n → ℝ => ∑ i, x i) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  have hmeas_g3 : Measurable g3 :=
    measurable_fst.prodMk (measurable_snd.add (hg3_meas.comp measurable_fst))
  have hmeas_g2 : Measurable g2 :=
    (measurable_fst.add (hg2_meas.comp measurable_snd)).prodMk measurable_snd
  have hvolR : volume R = ENNReal.ofReal m⁻¹ * volume T := by
    rw [← hpre, Measure.volume_eq_prod]
    rw [volume_preimage_scale_fst m hmne (g2 ⁻¹' (g3 ⁻¹' T)) ((hTmeas.preimage hmeas_g3).preimage hmeas_g2)]
    rw [volume_preimage_shear_fst (fun x : Fin n → ℝ => ∑ i, x i) hg2_meas (g3 ⁻¹' T) (hTmeas.preimage hmeas_g3)]
    rw [volume_preimage_shear_snd (fun s : ℝ => (fun _ : Fin n => (1 - s) / D)) hg3_meas T hTmeas]
    rw [abs_of_pos hm, ← Measure.volume_eq_prod]
  have hlb_le : lb ≤ D + 1 := by
    dsimp [lb]
    have : -1 / (D - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hDm1pos)
    linarith
  have hf_nn : ∀ s ∈ Set.Icc lb (D + 1), 0 ≤ f s := by
    intro s hs
    dsimp [f]
    have h1 : (D + 1) / D + -1 / D * s = (D + 1 - s) / D := by field_simp [hDne]; ring
    rw [h1]
    exact div_nonneg (by linarith [hs.2]) (le_of_lt hDpos)
  have hvolT : volume T = ENNReal.ofReal (∫ s in lb..(D + 1), (f s) ^ n / (Nat.factorial n : ℝ)) :=
    volume_fiber_simplex n lb (D + 1) hlb_le f hf_cont hf_nn
  have hint : ∫ s in lb..(D + 1), (f s) ^ n / (Nat.factorial n : ℝ) =
      D / (Nat.factorial (n + 1) : ℝ) * (D / (D - 1)) ^ (n + 1) := by
    rw [integral_linear_pow n lb (D + 1) ((D + 1) / D) (-1 / D) (div_ne_zero (by norm_num) hDne)]
    have htop : (D + 1) / D + -1 / D * (D + 1) = 0 := by field_simp [hDne]; ring
    have hbot : (D + 1) / D + -1 / D * lb = D / (D - 1) := by
      dsimp [lb]; field_simp [hDne, hDm1ne]; ring
    rw [htop, hbot, zero_pow (Nat.succ_ne_zero n)]
    field_simp [hDne]
    ring
  rw [hvolR, hvolT, hint, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hm))]
  have hnn_res : 0 ≤ m⁻¹ * (D / (Nat.factorial (n + 1) : ℝ) * (D / (D - 1)) ^ (n + 1)) := by
    positivity
  rw [ENNReal.toReal_ofReal hnn_res]
  field_simp [hmne]


private lemma geom_sum_fin (n : ℕ) (r : ℝ) :
    (1 - r) * (∑ j : Fin n, r ^ (j : ℕ)) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma volume_zeroSlice_aux (d n : ℕ) (hd : 2 ≤ d) (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    let D : ℝ := d
    let lb : ℝ := -1 / (D - 1)
    let ratio : ℝ := ((n : ℝ) - 1) / (D - 1)
    let Z : Set (Fin n → ℝ) :=
      {x | lb ≤ (∑ i, x i) ∧ (∀ i, (∑ j, x j) ≤ 1 + D * x i) ∧ (∑ j, x j) ≤ 1}
    (volume Z).toReal =
      D / ((D - 1) * (Nat.factorial n : ℝ)) * (∑ j : Fin n, ratio ^ (j : ℕ)) := by
  intro D lb ratio Z
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hDpos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hDm1pos : (0 : ℝ) < D - 1 := by
    have : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
    linarith
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hDm1ne : D - 1 ≠ 0 := ne_of_gt hDm1pos
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  let c₀ : ℝ := ((k + 1 : ℕ) : ℝ) / D
  let c₁ : ℝ := (D - ((k + 1 : ℕ) : ℝ)) / D
  let f : ℝ → ℝ := fun s => c₀ + c₁ * s
  let T : Set (ℝ × (Fin k → ℝ)) :=
    {q | lb ≤ q.1 ∧ q.1 ≤ 1 ∧ (∀ i, 0 ≤ q.2 i) ∧ (∑ i, q.2 i) ≤ f q.1}
  have hf_cont : Continuous f :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hTmeas : MeasurableSet T := measurableSet_simplex_fiber k lb 1 f hf_cont.measurable
  let g2 : ℝ × (Fin k → ℝ) → ℝ × (Fin k → ℝ) := fun p => (p.1 + ∑ i, p.2 i, p.2)
  let g3 : ℝ × (Fin k → ℝ) → ℝ × (Fin k → ℝ) := fun p => (p.1, p.2 + fun _ => (1 - p.1) / D)
  have hpre : e ⁻¹' (g2 ⁻¹' (g3 ⁻¹' T)) = Z := by
    ext x
    simp only [Set.mem_preimage, g2, g3, T, Z, Set.mem_ofPred_eq, Pi.add_apply, f]
    have he1 : (e x).1 = x (Fin.last k) := rfl
    have he2 : ∀ i : Fin k, (e x).2 i = x ((Fin.last k).succAbove i) := fun _ => rfl
    rw [he1]
    simp_rw [he2]
    have hsum_all : (∑ i : Fin (k + 1), x i) =
        x (Fin.last k) + ∑ i : Fin k, x ((Fin.last k).succAbove i) := by
      rw [Fin.sum_univ_succAbove _ (Fin.last k)]
    rw [← hsum_all]
    set s := ∑ i : Fin (k + 1), x i
    have hsum_u : (∑ i : Fin k, (x ((Fin.last k).succAbove i) + (1 - s) / D)) =
        (∑ i : Fin k, x ((Fin.last k).succAbove i)) + (k : ℝ) * ((1 - s) / D) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_u]
    have hlast : ∑ i : Fin k, x ((Fin.last k).succAbove i) = s - x (Fin.last k) := by linarith
    constructor
    · rintro ⟨hlb, hub, hu0, husum⟩
      refine ⟨hlb, fun i => ?_, hub⟩
      by_cases hi : i = Fin.last k
      · subst hi
        have h1 : D * ((∑ j : Fin k, x ((Fin.last k).succAbove j)) + (k : ℝ) * ((1 - s) / D)) ≤
            D * (c₀ + c₁ * s) :=
          mul_le_mul_of_nonneg_left husum (le_of_lt hDpos)
        have hL : D * ((∑ j : Fin k, x ((Fin.last k).succAbove j)) + (k : ℝ) * ((1 - s) / D)) =
            D * (s - x (Fin.last k)) + (k : ℝ) * (1 - s) := by
          rw [hlast]; field_simp [hDne]
        have hR : D * (c₀ + c₁ * s) = ((k + 1 : ℕ) : ℝ) + (D - ((k + 1 : ℕ) : ℝ)) * s := by
          dsimp [c₀, c₁]; field_simp [hDne]
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hR
        have h2 : D * (s - x (Fin.last k)) + (k : ℝ) * (1 - s) ≤
            (k : ℝ) + 1 + (D - ((k : ℝ) + 1)) * s := by linarith
        linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        have hj := hu0 j
        have := mul_nonneg (le_of_lt hDpos) hj
        have hmul : D * (x ((Fin.last k).succAbove j) + (1 - s) / D) =
            D * x ((Fin.last k).succAbove j) + (1 - s) := by field_simp [hDne]
        linarith
    · rintro ⟨hlb, hxi, hub⟩
      refine ⟨hlb, hub, fun j => ?_, ?_⟩
      · have hj := hxi ((Fin.last k).succAbove j)
        have h1 : 0 ≤ D * x ((Fin.last k).succAbove j) + (1 - s) := by linarith
        have h2 : x ((Fin.last k).succAbove j) + (1 - s) / D =
            (D * x ((Fin.last k).succAbove j) + (1 - s)) / D := by field_simp [hDne]
        rw [h2]
        exact div_nonneg h1 (le_of_lt hDpos)
      · have hlast_ineq := hxi (Fin.last k)
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have hnum : D * (s - x (Fin.last k)) + (k : ℝ) * (1 - s) ≤
            ((k + 1 : ℕ) : ℝ) + (D - ((k + 1 : ℕ) : ℝ)) * s := by rw [hcast]; linarith
        have hL : (∑ j : Fin k, x ((Fin.last k).succAbove j)) + (k : ℝ) * ((1 - s) / D) =
            (D * (s - x (Fin.last k)) + (k : ℝ) * (1 - s)) / D := by
          rw [hlast]; field_simp [hDne]
        have hR : c₀ + c₁ * s = (((k + 1 : ℕ) : ℝ) + (D - ((k + 1 : ℕ) : ℝ)) * s) / D := by
          dsimp [c₀, c₁]; field_simp [hDne]
        rw [hL, hR]
        exact div_le_div_of_nonneg_right hnum (le_of_lt hDpos)
  have hg3_meas : Measurable (fun s : ℝ => (fun _ : Fin k => (1 - s) / D)) :=
    Measurable.of_eval fun _ => (measurable_const.sub measurable_id).div_const D
  have hg2_meas : Measurable (fun x : Fin k → ℝ => ∑ i, x i) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  have hmeas_g3 : Measurable g3 :=
    measurable_fst.prodMk (measurable_snd.add (hg3_meas.comp measurable_fst))
  have hvolZ : volume Z = volume T := by
    rw [← hpre, hmp.measure_preimage_equiv, Measure.volume_eq_prod]
    rw [volume_preimage_shear_fst (fun x : Fin k → ℝ => ∑ i, x i) hg2_meas (g3 ⁻¹' T) (hTmeas.preimage hmeas_g3)]
    rw [volume_preimage_shear_snd (fun s : ℝ => (fun _ : Fin k => (1 - s) / D)) hg3_meas T hTmeas]
  have hlb_le : lb ≤ 1 := by
    dsimp [lb]
    have : -1 / (D - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hDm1pos)
    linarith
  have hflb : f lb = ratio := by
    dsimp [f, c₀, c₁, lb, ratio]
    field_simp [hDne, hDm1ne]
    ring
  have hf1 : f 1 = 1 := by
    dsimp [f, c₀, c₁]
    field_simp [hDne]
    ring
  have hratio_nn : 0 ≤ ratio := by
    dsimp [ratio]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn1
    exact div_nonneg (by linarith) (le_of_lt hDm1pos)
  have hc1_nn : 0 ≤ c₁ := by
    dsimp [c₁]
    have : ((k + 1 : ℕ) : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hnd
    exact div_nonneg (by linarith) (le_of_lt hDpos)
  have hf_nn : ∀ s ∈ Set.Icc lb 1, 0 ≤ f s := by
    intro s hs
    have : f lb ≤ f s := by dsimp [f]; nlinarith [hs.1, hc1_nn]
    linarith [hflb, hratio_nn]
  have hvolT : volume T = ENNReal.ofReal (∫ s in lb..1, (f s) ^ k / (Nat.factorial k : ℝ)) :=
    volume_fiber_simplex k lb 1 hlb_le f hf_cont hf_nn
  have hint : ∫ s in lb..1, (f s) ^ k / (Nat.factorial k : ℝ) =
      D / ((D - 1) * (Nat.factorial (k + 1) : ℝ)) * (∑ j : Fin (k + 1), ratio ^ (j : ℕ)) := by
    by_cases hkd : k + 1 = d
    · have hD_eq : D = ((k + 1 : ℕ) : ℝ) := by dsimp [D]; exact_mod_cast hkd.symm
      have hc1_zero : c₁ = 0 := by dsimp [c₁]; rw [hD_eq, sub_self, zero_div]
      have hc0_one : c₀ = 1 := by dsimp [c₀]; rw [hD_eq, div_self (by positivity)]
      have hratio_one : ratio = 1 := by
        dsimp [ratio]; rw [hD_eq, div_self (by linarith)]
      have hfun : (fun s : ℝ => (f s) ^ k / (Nat.factorial k : ℝ)) =
          fun _ => (1 : ℝ) / (Nat.factorial k : ℝ) := by
        ext s; simp [f, hc0_one, hc1_zero]
      rw [hfun, intervalIntegral.integral_const, smul_eq_mul]
      simp only [hratio_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hsub : 1 - lb = D / (D - 1) := by dsimp [lb]; field_simp [hDm1ne]; ring
      rw [hsub, Nat.factorial_succ, Nat.cast_mul]
      have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfacne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hDm1ne, hk1ne, hfacne]
    · have hc1_ne : c₁ ≠ 0 := by
        dsimp [c₁]
        have hlt : ((k + 1 : ℕ) : ℝ) < D := by dsimp [D]; exact_mod_cast Nat.lt_of_le_of_ne hnd hkd
        exact div_ne_zero (by linarith) hDne
      rw [integral_linear_pow k lb 1 c₀ c₁ hc1_ne]
      have h1 : c₀ + c₁ * 1 = 1 := hf1
      have h2 : c₀ + c₁ * lb = ratio := hflb
      rw [h1, h2, one_pow]
      have h1mr : 1 - ratio = (D - ((k + 1 : ℕ) : ℝ)) / (D - 1) := by
        dsimp [ratio]; field_simp [hDm1ne]; ring
      have hgeom := geom_sum_fin (k + 1) ratio
      have hsub_ne : D - ((k + 1 : ℕ) : ℝ) ≠ 0 := by
        have hlt : ((k + 1 : ℕ) : ℝ) < D := by dsimp [D]; exact_mod_cast Nat.lt_of_le_of_ne hnd hkd
        linarith
      have h1mr_ne : 1 - ratio ≠ 0 := by rw [h1mr]; exact div_ne_zero hsub_ne hDm1ne
      have hsum_eq : 1 - ratio ^ (k + 1) = (1 - ratio) * (∑ j : Fin (k + 1), ratio ^ (j : ℕ)) :=
        hgeom.symm
      rw [hsum_eq, h1mr]
      dsimp [c₁]
      have hfacne : (Nat.factorial (k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      field_simp [hDne, hDm1ne, hsub_ne, hfacne]
  rw [hvolZ, hvolT, hint]
  have hnn_res : 0 ≤ D / ((D - 1) * (Nat.factorial (k + 1) : ℝ)) *
      (∑ j : Fin (k + 1), ratio ^ (j : ℕ)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => pow_nonneg hratio_nn _)
  rw [ENNReal.toReal_ofReal hnn_res]

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  dsimp only
  set D : ℝ := (d : ℝ)
  have hDpos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hDm1pos : (0 : ℝ) < D - 1 := by
    have : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
    linarith
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hDm1ne : D - 1 ≠ 0 := ne_of_gt hDm1pos
  have hsqrtpos : (0 : ℝ) < Real.sqrt (D - 1) := Real.sqrt_pos.mpr hDm1pos
  have hsqrtne : Real.sqrt (D - 1) ≠ 0 := ne_of_gt hsqrtpos
  have hscale_mul : (Real.sqrt (D - 1) / D) * (D / (D - 1)) = 1 / Real.sqrt (D - 1) := by
    have hsq : Real.sqrt (D - 1) * Real.sqrt (D - 1) = D - 1 :=
      Real.mul_self_sqrt (le_of_lt hDm1pos)
    field_simp [hDne, hDm1ne, hsqrtne]
    nlinarith [hsq]
  constructor
  · -- Part 1: maximalRegion
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
    let R : Set (ℝ × (Fin d → ℝ)) :=
      {p | -1 / (D - 1) ≤ (∑ i, p.2 i) + 1 * p.1 ∧
        (∀ i, (∑ j, p.2 j) + 1 * p.1 ≤ 1 + D * p.2 i) ∧
        (∑ j, p.2 j) + 1 * p.1 ≤ 1 + D * p.1}
    have hpre : e ⁻¹' R =
        {x : Fin (d + 1) → ℝ | -1 / (D - 1) ≤ ∑ i, x i ∧ ∀ i, ∑ j, x j ≤ 1 + D * x i} := by
      ext x
      simp only [Set.mem_preimage, R, Set.mem_ofPred_eq, one_mul]
      have he1 : (e x).1 = x (Fin.last d) := rfl
      have he2 : ∀ i : Fin d, (e x).2 i = x ((Fin.last d).succAbove i) := fun _ => rfl
      rw [he1]
      simp_rw [he2]
      have hsum : (∑ i : Fin (d + 1), x i) =
          (∑ i : Fin d, x ((Fin.last d).succAbove i)) + x (Fin.last d) := by
        rw [Fin.sum_univ_succAbove _ (Fin.last d), add_comm]
      rw [← hsum]
      constructor
      · rintro ⟨hlb, hxi, hlast⟩
        refine ⟨hlb, fun i => ?_⟩
        by_cases hi : i = Fin.last d
        · subst hi; exact hlast
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          exact hxi j
      · rintro ⟨hlb, hall⟩
        exact ⟨hlb, fun j => hall _, hall (Fin.last d)⟩
    have hvol : volume {x : Fin (d + 1) → ℝ | -1 / (D - 1) ≤ ∑ i, x i ∧ ∀ i, ∑ j, x j ≤ 1 + D * x i} =
        volume R := by
      rw [← hpre, hmp.measure_preimage_equiv]
    rw [hvol, volume_channel_aux d d hd 1 (by norm_num) (by ring)]
    rw [one_mul, ← mul_assoc, mul_comm ((Real.sqrt (D - 1) / D) ^ (d + 1)), mul_assoc,
      ← mul_pow]
    change D / (Nat.factorial (d + 1) : ℝ) * ((Real.sqrt (D - 1) / D) * (D / (D - 1))) ^ (d + 1) = _
    rw [hscale_mul]
  · -- Part 2 & 3: channelRegion and zeroSlice
    intro n hn1 hnd
    set m : ℝ := D + 1 - (n : ℝ)
    have hm : 0 < m := by
      dsimp [m]
      have : (n : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hnd
      linarith
    have hmn : (n : ℝ) + m = (d : ℝ) + 1 := by dsimp [m, D]; ring
    have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    have hsqrtm_ne : Real.sqrt m ≠ 0 := ne_of_gt hsqrtm_pos
    constructor
    · -- channelRegion: swap ((Fin n → ℝ) × ℝ) to (ℝ × (Fin n → ℝ))
      have hmp : MeasurePreserving
          (MeasurableEquiv.prodComm : (Fin n → ℝ) × ℝ ≃ᵐ ℝ × (Fin n → ℝ))
          ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
          ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
        MeasureTheory.Measure.measurePreserving_swap
      let R : Set (ℝ × (Fin n → ℝ)) :=
        {p | -1 / (D - 1) ≤ (∑ i, p.2 i) + m * p.1 ∧
          (∀ i, (∑ j, p.2 j) + m * p.1 ≤ 1 + D * p.2 i) ∧
          (∑ j, p.2 j) + m * p.1 ≤ 1 + D * p.1}
      have hpre : Prod.swap ⁻¹' R =
          {p : (Fin n → ℝ) × ℝ | -1 / (D - 1) ≤ (∑ i, p.1 i) + m * p.2 ∧
            (∀ i, (∑ j, p.1 j) + m * p.2 ≤ 1 + D * p.1 i) ∧
            (∑ j, p.1 j) + m * p.2 ≤ 1 + D * p.2} := by
        ext ⟨x, t⟩; rfl
      have hvol : volume {p : (Fin n → ℝ) × ℝ | -1 / (D - 1) ≤ (∑ i, p.1 i) + m * p.2 ∧
            (∀ i, (∑ j, p.1 j) + m * p.2 ≤ 1 + D * p.1 i) ∧
            (∑ j, p.1 j) + m * p.2 ≤ 1 + D * p.2} = volume R := by
        rw [← hpre, Measure.volume_eq_prod, Measure.volume_eq_prod]
        exact hmp.measure_preimage_equiv R
      rw [hvol, volume_channel_aux d n hd m hm hmn]
      have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (le_of_lt hm)
      have hpow : (Real.sqrt (D - 1) / D) ^ (n + 1) * (D / (D - 1)) ^ (n + 1) =
          (1 / Real.sqrt (D - 1)) ^ (n + 1) := by
        rw [← mul_pow, hscale_mul]
      calc Real.sqrt m * (Real.sqrt (D - 1) / D) ^ (n + 1) *
            (D / (m * (Nat.factorial (n + 1) : ℝ)) * (D / (D - 1)) ^ (n + 1))
          = (Real.sqrt m * (D / (m * (Nat.factorial (n + 1) : ℝ)))) *
              ((Real.sqrt (D - 1) / D) ^ (n + 1) * (D / (D - 1)) ^ (n + 1)) := by ring
        _ = (D / (Real.sqrt m * (Nat.factorial (n + 1) : ℝ))) *
              (1 / Real.sqrt (D - 1)) ^ (n + 1) := by
            rw [hpow]; congr 1
            have hfacne : (Nat.factorial (n + 1) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
            field_simp [ne_of_gt hm, hsqrtm_ne, hfacne]
            nlinarith [hsq]
    · -- zeroSlice
      have hZ_eq :
          {x : Fin n → ℝ | -1 / (D - 1) ≤ (∑ i, x i) + m * 0 ∧
            (∀ i, (∑ j, x j) + m * 0 ≤ 1 + D * x i) ∧
            (∑ j, x j) + m * 0 ≤ 1 + D * 0} =
          {x : Fin n → ℝ | -1 / (D - 1) ≤ (∑ i, x i) ∧
            (∀ i, (∑ j, x j) ≤ 1 + D * x i) ∧ (∑ j, x j) ≤ 1} := by
        ext x; simp
      change (Real.sqrt (D - 1) / D) ^ n *
          (volume {x : Fin n → ℝ | -1 / (D - 1) ≤ (∑ i, x i) + m * 0 ∧
            (∀ i, (∑ j, x j) + m * 0 ≤ 1 + D * x i) ∧
            (∑ j, x j) + m * 0 ≤ 1 + D * 0}).toReal = _
      rw [hZ_eq, volume_zeroSlice_aux d n hd hn1 hnd]
      ring

