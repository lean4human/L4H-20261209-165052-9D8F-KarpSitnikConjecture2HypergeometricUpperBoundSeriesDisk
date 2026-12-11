import Target

/-!
Counterexample to the sum-condition form of Karp–Sitnik Conjecture 2.

Take `q = 2`, `a = (2, 2)`, `b = (3/2, 3)`, `σ = 1` and `x = 1/2`. The hypotheses hold:
`∑ (b i - a i) = 1/2 > 0`, `σ ≤ a i`, and the Gamma product equals
`Γ(2)Γ(1/2) / (Γ(3/2)Γ(1)) · Γ(2)Γ(2) / (Γ(3)Γ(1)) = 2 · 1/2 = 1`. So the claimed bound is
`1 / (1 + 1/2) = 2/3`.

With `u n = pochRatio a b n / 2^n`, the series is `∑ (-1)^n u n`, and
`u (n+1) = (n+2)^2 / (2 (n+3/2)(n+3)) · u n ≤ u n / 2`. So `u` is nonnegative, summable and
antitone, and the alternating series is at least its partial sum of six terms, which is
already larger than `2/3`. Hence the series value is not below the bound.

The argument is adapted from the TrureTuring declaration
`D5/S3/Analytic/KarpSitnikLuke/UpperResult` at commit
2882afff00aba75d4fbf75339d3ca237942c4588 (Apache-2.0), restated against the target
definitions `KarpSitnikLukeUpper.*`; the value `Γ(3) = 2` is the one from
`D5/S3/Analytic/HypergeometricShiftTuran/Defs` at the same commit.
-/

open Filter Topology Polynomial

private noncomputable def ksU (n : ℕ) : ℝ :=
  KarpSitnikLukeUpper.pochRatio (fun _ : Fin 2 => 2) ![(3/2:ℝ), 3] n * (1/2)^n

private theorem ks_u_nonneg (n : ℕ) : 0 ≤ ksU n := by
  have hp := (ascPochhammer_pos n (2:ℝ) (by norm_num)).le
  have hq := (ascPochhammer_pos n (3/2:ℝ) (by norm_num)).le
  have hr := (ascPochhammer_pos n (3:ℝ) (by norm_num)).le
  unfold ksU KarpSitnikLukeUpper.pochRatio
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  positivity

private theorem ks_u_step (n : ℕ) :
    ksU (n+1) = ((n+2)^2 / (2 * (n+3/2) * (n+3))) * ksU n := by
  have hp := (ascPochhammer_pos n (3/2:ℝ) (by norm_num)).ne'
  have hq := (ascPochhammer_pos n (3:ℝ) (by norm_num)).ne'
  have hn : (n:ℝ)+3/2 ≠ 0 := by positivity
  have hn' : (n:ℝ)+3 ≠ 0 := by positivity
  unfold ksU KarpSitnikLukeUpper.pochRatio
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ascPochhammer_succ_eval, pow_succ]
  field_simp
  ring

private theorem ks_u_half (n : ℕ) : ksU (n+1) ≤ (1/2:ℝ) * ksU n := by
  rw [ks_u_step]
  apply mul_le_mul_of_nonneg_right _ (ks_u_nonneg n)
  apply (div_le_iff₀ (by positivity : 0 < 2*((n:ℝ)+3/2)*(n+3))).2
  have hn := Nat.cast_nonneg (α := ℝ) n
  nlinarith

private theorem ks_u_summable : Summable ksU := by
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ) < 1)
  exact Filter.Eventually.of_forall (fun n => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (ks_u_nonneg _)] using ks_u_half n)

private theorem ks_term_eq (n : ℕ) :
    KarpSitnikLukeUpper.term 1 (fun _ : Fin 2 => 2) ![(3/2:ℝ), 3] (-1/2) n = (-1)^n * ksU n := by
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  unfold KarpSitnikLukeUpper.term ksU
  rw [ascPochhammer_eval_one, show (-1/2:ℝ) = -1*(1/2) by ring, mul_pow]
  field_simp

private theorem ks_witness_summable :
    Summable (KarpSitnikLukeUpper.term 1 (fun _ : Fin 2 => 2) ![(3/2:ℝ), 3] (-1/2)) := by
  exact (ks_u_summable.alternating).congr (fun n => (ks_term_eq n).symm)

private theorem ks_witness_lower :
    2/3 < KarpSitnikLukeUpper.hyper 1 (fun _ : Fin 2 => 2) ![(3/2:ℝ), 3] (-1/2) := by
  have hm : Antitone ksU := antitone_nat_of_succ_le (fun n =>
    (ks_u_half n).trans (mul_le_of_le_one_left (ks_u_nonneg n) (by norm_num)))
  have hu := hm.alternating_series_le_tendsto ks_u_summable.tendsto_alternating_series_tsum 3
  have he : (2/3:ℝ) < (∑ n ∈ Finset.range (2*3), (-1:ℝ)^n * ksU n) := by
    norm_num [ksU, KarpSitnikLukeUpper.pochRatio, Fin.prod_univ_two, Finset.sum_range_succ,
      ascPochhammer_succ_eval, ascPochhammer_zero]
  unfold KarpSitnikLukeUpper.hyper
  simp_rw [ks_term_eq]
  exact he.trans_le hu

private theorem ks_gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

private theorem ks_witness_gamma :
    KarpSitnikLukeUpper.gammaProduct 1 (fun _ : Fin 2 => 2) ![(3/2:ℝ), 3] = 1 := by
  have hg : Real.Gamma (1/2:ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/2)).ne'
  have hhalf : Real.Gamma (3/2:ℝ) = (1/2) * Real.Gamma (1/2:ℝ) := by
    convert Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0) using 1
    norm_num
  unfold KarpSitnikLukeUpper.gammaProduct
  rw [Fin.prod_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [ks_gamma_three]
  norm_num [Real.Gamma_two, Real.Gamma_one, hhalf]
  field_simp

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hc
  have h := hc 2 (fun _ : Fin 2 => 2) ![(3/2:ℝ), 3] 1 (1/2)
    (by norm_num) (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by simpa only [neg_div] using ks_witness_summable)
    (by rw [ks_witness_gamma]; norm_num)
  rw [ks_witness_gamma] at h
  norm_num only [one_div_one, Real.one_rpow, Real.rpow_one] at h
  exact (not_lt_of_ge ks_witness_lower.le) (by simpa only [neg_div] using h)
