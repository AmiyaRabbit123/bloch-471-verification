module

public import Choi.Analysis

/- Bonk estimates adapted from G. Du (2026), via P. Zeng 0.458. CC BY-NC-SA 4.0.
   The quantitative estimate is exposed separately for use in the radial argument. -/
@[expose] public section
namespace C57a
open Complex Metric Set Filter Topology Real

private lemma bonk_aux_g_props {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 = 1) (hf'0 : deriv f 0 = 0)
    (hf_bnd : ∀ ζ ∈ ball 0 1, (1 - ‖ζ‖ ^ 2) * ‖f ζ‖ ≤ 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    let zmap : ℂ → ℂ := fun w => ((Real.sqrt 3 / 4 : ℝ) : ℂ) * (1 - w)
    let g : ℂ → ℂ := fun w => ((3 + w) / 4) ^ 2 * f ((ρ : ℂ) * zmap w)
    DifferentiableOn ℂ g (ball 0 (11 / 10)) ∧
    g 1 = 1 ∧
    deriv g 1 = 1 / 2 ∧
    (∀ w ∈ sphere (0 : ℂ) 1, w ≠ 1 → ‖g w‖ < 1) ∧
    (∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ < 1) := by
  intro zmap g
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hzmap_in : ∀ w ∈ ball (0 : ℂ) (11 / 10), zmap w ∈ ball 0 1 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    simp only [zmap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 4)]
    have h1w : ‖1 - w‖ ≤ 1 + ‖w‖ := by simpa using norm_sub_le (1 : ℂ) w
    have hs3_lt : Real.sqrt 3 < 18 / 10 := by nlinarith [hs3_sq, hs3_pos]
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (ball 0 (11 / 10)) := by
    intro w hw
    have hzw : (ρ : ℂ) * zmap w ∈ ball 0 1 := by
      have hz1 : ‖zmap w‖ < 1 := mem_ball_zero_iff.mp (hzmap_in w hw)
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      nlinarith [hρ.2, norm_nonneg (zmap w)]
    have hfd := hf_diff.differentiableAt (isOpen_ball.mem_nhds hzw)
    have hzmd : DifferentiableAt ℂ (fun ξ : ℂ => (ρ : ℂ) * zmap ξ) w := by
      simp only [zmap]
      exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_mul _ |>.const_mul _
    have hpre : DifferentiableAt ℂ (fun ξ : ℂ => ((3 + ξ) / 4) ^ 2) w :=
      (((differentiableAt_const (3 : ℂ)).add differentiableAt_id).div_const 4).pow 2
    exact (hpre.mul (hfd.comp w hzmd)).differentiableWithinAt
  have hcirc_id : ∀ w : ℂ, ‖w‖ = 1 → ‖(3 + w) / 4‖ ^ 2 = 1 - ‖zmap w‖ ^ 2 := by
    intro w hw
    have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hw
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    have hsq : ∀ ζ : ℂ, ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := fun ζ => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hL : ‖(3 + w) / 4‖ ^ 2 = (5 + 3 * w.re) / 8 := by
      rw [norm_div, div_pow, hsq (3 + w)]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]; simp only [Complex.add_re, Complex.add_im]
      norm_num; linarith
    have hR : 1 - ‖zmap w‖ ^ 2 = (5 + 3 * w.re) / 8 := by
      simp only [zmap, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 4), mul_pow, div_pow, hs3_sq]
      rw [hsq (1 - w)]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      linarith
    rw [hL, hR]
  have hg_sphere_lt : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 1 → ‖g w‖ < 1 := by
    intro w hw hw1
    have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hz_ne : zmap w ≠ 0 := by
      simp only [zmap]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (sub_ne_zero.mpr hw1.symm)
    have hz_pos : 0 < ‖zmap w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    have hz1 : ‖zmap w‖ < 1 := mem_ball_zero_iff.mp (hzmap_in w (by
      rw [mem_ball_zero_iff, hwn]; norm_num))
    have hzw_in : (ρ : ℂ) * zmap w ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      nlinarith [hρ.2, norm_nonneg (zmap w)]
    have hb := hf_bnd ((ρ : ℂ) * zmap w) hzw_in
    have hρz : ‖(ρ : ℂ) * zmap w‖ ^ 2 = ρ ^ 2 * ‖zmap w‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le, mul_pow]
    rw [hρz] at hb
    have hstrict : 1 - ‖zmap w‖ ^ 2 < 1 - ρ ^ 2 * ‖zmap w‖ ^ 2 := by
      have hρ2 : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
      nlinarith
    have hgw : ‖g w‖ = (1 - ‖zmap w‖ ^ 2) * ‖f ((ρ : ℂ) * zmap w)‖ := by
      simp only [g, norm_mul, norm_pow, hcirc_id w hwn]
    rw [hgw]
    by_cases hf0' : ‖f ((ρ : ℂ) * zmap w)‖ = 0
    · simp [hf0']
    · have hfpos : 0 < ‖f ((ρ : ℂ) * zmap w)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0')
      calc (1 - ‖zmap w‖ ^ 2) * ‖f ((ρ : ℂ) * zmap w)‖
          < (1 - ρ ^ 2 * ‖zmap w‖ ^ 2) * ‖f ((ρ : ℂ) * zmap w)‖ :=
            mul_lt_mul_of_pos_right hstrict hfpos
        _ ≤ 1 := hb
  have hg1 : g 1 = 1 := by simp [g, zmap, hf0]; norm_num
  have hg_sphere_le : ∀ w ∈ sphere (0 : ℂ) 1, ‖g w‖ ≤ 1 := by
    intro w hw
    by_cases hw1 : w = 1
    · simp [hw1, hg1]
    · exact (hg_sphere_lt w hw hw1).le
  have hg_dc : DiffContOnCl ℂ g (ball 0 1) := by
    refine ⟨hg_diff.mono (ball_subset_ball (by norm_num)), ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hg_diff.continuousOn.mono (closedBall_subset_ball (by norm_num))
  have hg_ball_le : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ 1 := fun w hw =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_dc
      (fun ξ hξ => hg_sphere_le ξ (frontier_ball_subset_sphere hξ)) (subset_closure hw)
  have hg_ball_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ < 1 := by
    intro w hw
    rcases lt_or_eq_of_le (hg_ball_le w hw) with hlt | heq
    · exact hlt
    · exfalso
      have hmax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) w := fun ξ hξ => by
        simpa [heq] using hg_ball_le ξ hξ
      have hconst := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_dc hw hmax
      have hm1 : (-1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]; simp
      have hgm1 : ‖g (-1)‖ = 1 := by simpa [heq] using hconst hm1
      have hlt1 : ‖g (-1)‖ < 1 := hg_sphere_lt (-1) (by simp) (by norm_num)
      linarith
  have hg'_1 : deriv g 1 = 1 / 2 := by
    have hpre : HasDerivAt (fun w : ℂ => ((3 + w) / 4) ^ 2) (1 / 2) 1 := by
      have h1 : HasDerivAt (fun w : ℂ => (3 + w) / 4) (1 / 4) 1 := by
        simpa using ((hasDerivAt_id (1 : ℂ)).const_add (3 : ℂ)).div_const 4
      have h2 := h1.fun_pow 2
      convert h2 using 1; norm_num
    have hfd0 : HasDerivAt f 0 ((ρ : ℂ) * zmap 1) := by
      have h0 : (ρ : ℂ) * zmap 1 = 0 := by simp [zmap]
      rw [h0]
      have := (hf_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      rwa [hf'0] at this
    have hzm1 : HasDerivAt (fun w : ℂ => (ρ : ℂ) * zmap w)
        (-((ρ : ℂ) * ((Real.sqrt 3 / 4 : ℝ) : ℂ))) 1 := by
      have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
      simpa [zmap] using (h1.const_mul ((Real.sqrt 3 / 4 : ℝ) : ℂ)).const_mul (ρ : ℂ)
    have hfc : HasDerivAt (fun w : ℂ => f ((ρ : ℂ) * zmap w)) 0 1 := by
      simpa [Function.comp_def] using hfd0.comp 1 hzm1
    have hprod := hpre.fun_mul hfc
    have hg_val : f ((ρ : ℂ) * zmap 1) = 1 := by simp [zmap, hf0]
    simpa [g, hg_val] using hprod.deriv
  exact ⟨hg_diff, hg1, hg'_1, hg_sphere_lt, hg_ball_lt⟩

private lemma bonk_cayley_re_nonneg {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 (11 / 10))) (hg1 : g 1 = 1) (hg'_1 : deriv g 1 = 1 / 2)
    (hg_sphere_lt : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 1 → ‖g w‖ < 1)
    (hg_ball_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ < 1)
    {w0 : ℂ} (hw0 : w0 ∈ ball (0 : ℂ) 1) :
    0 ≤ ((1 + g w0) / (1 - g w0) - 2 * (1 + w0) / (1 - w0)).re := by
  set h : ℂ → ℂ := dslope g 1
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) (11 / 10) := by rw [mem_ball_zero_iff]; norm_num
  have hh_diff : DifferentiableOn ℂ h (ball 0 (11 / 10)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h1_mem)).mpr hg_diff
  have hh1 : h 1 = 1 / 2 := by simp [h, dslope_same, hg'_1]
  have hh_ne : ∀ w ∈ closedBall (0 : ℂ) 1, h w ≠ 0 := by
    intro w hw
    by_cases hw1 : w = 1
    · rw [hw1, hh1]; norm_num
    · simp only [h, dslope_of_ne _ hw1, slope_def_field, hg1]
      have hgw_lt : ‖g w‖ < 1 := by
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with hlt | heq
        · exact hg_ball_lt w (mem_ball_zero_iff.mpr hlt)
        · exact hg_sphere_lt w (mem_sphere_zero_iff_norm.mpr heq) hw1
      have hnum_ne : g w - 1 ≠ 0 := by
        intro he; rw [sub_eq_zero.mp he, norm_one] at hgw_lt; linarith
      exact div_ne_zero hnum_ne (sub_ne_zero.mpr hw1)
  set dh : ℂ → ℂ := dslope h 1
  have hdh_diff : DifferentiableOn ℂ dh (ball 0 (11 / 10)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h1_mem)).mpr hh_diff
  set u_fn : ℂ → ℂ := fun w => 4 * dh w / h w + 1
  have hu_diff_cl : DifferentiableOn ℂ u_fn (closedBall 0 1) := fun w hw => by
    have hwb : w ∈ ball (0 : ℂ) (11 / 10) := closedBall_subset_ball (by norm_num) hw
    have h1 := (hdh_diff.differentiableAt (isOpen_ball.mem_nhds hwb)).const_mul 4
    have h2 := hh_diff.differentiableAt (isOpen_ball.mem_nhds hwb)
    exact ((h1.div h2 (hh_ne w hw)).add_const 1).differentiableWithinAt
  have hu_eq : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 1 →
      u_fn w = (1 + g w) / (1 - g w) - 2 * (1 + w) / (1 - w) := by
    intro w hw hw1
    have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hhw : h w ≠ 0 := hh_ne w hw
    have hg_id : g w = 1 + (w - 1) * h w := by
      have := sub_smul_dslope g 1 w
      simp only [smul_eq_mul, hg1] at this
      linear_combination -this
    have hh_id : h w = 1 / 2 + (w - 1) * dh w := by
      have := sub_smul_dslope h 1 w
      simp only [smul_eq_mul, hh1] at this
      linear_combination -this
    have h1g : 1 - g w = (1 - w) * h w := by linear_combination -hg_id
    have hpg : 1 + g w = 2 + (w - 1) * h w := by linear_combination hg_id
    have hdh_val : 2 * (1 - w) * dh w = 1 - 2 * h w := by linear_combination 2 * hh_id
    simp only [u_fn]
    rw [h1g, hpg]
    field_simp [hhw, h1w_ne]
    linear_combination 2 * hdh_val
  have hu_re_sphere_gt : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 1 → 0 ≤ (u_fn w).re := by
    intro w hw hw1
    rw [hu_eq w (sphere_subset_closedBall hw) hw1, Complex.sub_re]
    have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hre_cayley : ∀ ζ : ℂ, 1 - ζ ≠ 0 →
        ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
      intro ζ _hζ
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      rw [hsq]; ring
    have hw_re0 : (2 * (1 + w) / (1 - w)).re = 0 := by
      rw [show 2 * (1 + w) / (1 - w) = ((2 : ℝ) : ℂ) * ((1 + w) / (1 - w)) by push_cast; ring,
        Complex.re_ofReal_mul, hre_cayley w h1w_ne, hwn]; ring
    have hgw_lt : ‖g w‖ < 1 := hg_sphere_lt w hw hw1
    have h1g_ne : 1 - g w ≠ 0 := by
      intro he
      have hge1 : g w = 1 := (sub_eq_zero.mp he).symm
      rw [hge1, norm_one] at hgw_lt; linarith
    rw [hw_re0, sub_zero, hre_cayley (g w) h1g_ne]
    exact div_nonneg (by nlinarith [norm_nonneg (g w)]) (sq_nonneg _)
  have hu_re_sphere : ∀ w ∈ sphere (0 : ℂ) 1, 0 ≤ (u_fn w).re := by
    intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      have htend_e : Tendsto (fun n : ℕ => Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))
          atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
          have hr : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const I
        simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp h0
      have h1_cl : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff]; simp
      have hc_u : ContinuousWithinAt (fun ξ => (u_fn ξ).re) (closedBall 0 1) 1 :=
        Complex.continuous_re.continuousAt.comp_continuousWithinAt (hu_diff_cl.continuousOn 1 h1_cl)
      have htend_re : Tendsto (fun n : ℕ => (u_fn (Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))).re)
          atTop (𝓝 (u_fn 1).re) := by
        refine hc_u.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_e ?_)
        exact Eventually.of_forall fun n => by
          rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
      refine ge_of_tendsto htend_re (Eventually.of_forall fun n => ?_)
      refine hu_re_sphere_gt _ ?_ ?_
      · rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
      · intro heq
        have hcos : Real.cos (1 / ((n : ℝ) + 1)) = 1 := by
          have hre := congrArg Complex.re heq
          rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
          exact hre
        have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hlt : (1 : ℝ) / ((n : ℝ) + 1) < Real.pi := by
          have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith [Real.two_le_pi]
        have hlt1 : Real.cos (1 / ((n : ℝ) + 1)) < 1 := by
          have := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
            ⟨hpos.le, hlt.le⟩ hpos
          simpa using this
        linarith
    · exact hu_re_sphere_gt w hw hw1
  have hexp_dc : DiffContOnCl ℂ (fun w => Complex.exp (-u_fn w)) (ball 0 1) := by
    refine ⟨fun w hw => ?_, ?_⟩
    · have hmem : closedBall (0 : ℂ) 1 ∈ 𝓝 w :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
      exact ((hu_diff_cl.differentiableAt hmem).neg.cexp).differentiableWithinAt
    · rw [closure_ball (0 : ℂ) one_ne_zero]
      exact Complex.continuous_exp.comp_continuousOn hu_diff_cl.continuousOn.neg
  have hu0 : 0 ≤ (u_fn w0).re := by
    have hle1 : ‖Complex.exp (-u_fn w0)‖ ≤ 1 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hexp_dc
        (fun ξ hξ => by
          rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
          linarith [hu_re_sphere ξ (frontier_ball_subset_sphere hξ)]) (subset_closure hw0)
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff] at hle1
    linarith
  have hw0_ne1 : w0 ≠ 1 := by
    intro h; rw [h, mem_ball_zero_iff, norm_one] at hw0; linarith
  rwa [hu_eq w0 (ball_subset_closedBall hw0) hw0_ne1] at hu0

private lemma bonk_cayley_real_lower {g_val : ℂ} {w0 : ℝ}
    (hg_lt : ‖g_val‖ < 1) (hw0_gt : -1 < w0) (hw0_lt : w0 < 1)
    (hu0 : 0 ≤ ((1 + g_val) / (1 - g_val) - 2 * (1 + (w0 : ℂ)) / (1 - (w0 : ℂ))).re) :
    (1 + 3 * w0) / (3 + w0) ≤ g_val.re := by
  have h1gw_ne : 1 - g_val ≠ 0 := by
    intro he
    have hge1 : g_val = 1 := (sub_eq_zero.mp he).symm
    rw [hge1, norm_one] at hg_lt; linarith
  have hM_pos : 0 < 2 * (1 + w0) / (1 - w0) := div_pos (by linarith) (by linarith)
  set M : ℝ := 2 * (1 + w0) / (1 - w0)
  have hre_cayley_g : ((1 + g_val) / (1 - g_val)).re =
      (1 - ‖g_val‖ ^ 2) / ‖1 - g_val‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    have hsq : ‖g_val‖ ^ 2 = g_val.re ^ 2 + g_val.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    rw [hsq]; ring
  have hre_w0 : (2 * (1 + (w0 : ℂ)) / (1 - (w0 : ℂ))).re = M := by
    have : (2 * (1 + (w0 : ℂ)) / (1 - (w0 : ℂ))) = (M : ℂ) := by
      simp only [M]; push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, hre_cayley_g, hre_w0] at hu0
  have hden_pos : 0 < ‖1 - g_val‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1gw_ne)
  have hM_ineq : M * ‖1 - g_val‖ ^ 2 ≤ 1 - ‖g_val‖ ^ 2 :=
    (le_div_iff₀ hden_pos).mp (by linarith)
  have hnorm_expand : ‖1 - g_val‖ ^ 2 = (1 - g_val.re) ^ 2 + g_val.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hnorm_g : ‖g_val‖ ^ 2 = g_val.re ^ 2 + g_val.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm_expand, hnorm_g] at hM_ineq
  have hx_ge : (M - 1) / (M + 1) ≤ g_val.re := by
    set x := g_val.re
    have hy2 : 0 ≤ (M + 1) * g_val.im ^ 2 := by positivity
    have hquad : (M + 1) * x ^ 2 - 2 * M * x + (M - 1) ≤ 0 := by nlinarith
    have hfac : ((M + 1) * x - (M - 1)) * (x - 1) ≤ 0 := by linarith
    have hx_lt1 : x < 1 := lt_of_le_of_lt (Complex.re_le_norm _) hg_lt
    have hge0 : 0 ≤ (M + 1) * x - (M - 1) := by nlinarith
    exact (div_le_iff₀ (by linarith : 0 < M + 1)).mpr (by linarith)
  have hstep1 : (M - 1) / (M + 1) = (1 + 3 * w0) / (3 + w0) := by
    have h1w : 1 - w0 ≠ 0 := by linarith
    have hdenM : 2 * (1 + w0) / (1 - w0) + 1 ≠ 0 := by linarith
    have h3w : 3 + w0 ≠ 0 := by linarith
    simp only [M]
    rw [div_eq_div_iff hdenM h3w]
    field_simp [h1w]; ring
  rwa [hstep1] at hx_ge

theorem bonk_lower {F : ℂ → ℂ} (hF : InBlochClass F)
    {z : ℂ} (hz : z ∈ ball 0 (1 / Real.sqrt 3)) :
    (1 - Real.sqrt 3 * ‖z‖) / (1 - ‖z‖ / Real.sqrt 3)^3 ≤ (deriv F z).re := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases hz0 : z = 0
  · simp [hz0, hF.2.2.1]
  set t : ℝ := ‖z‖
  have ht_pos : 0 < t := norm_pos_iff.mpr hz0
  have ht_lt : t < 1 / Real.sqrt 3 := mem_ball_zero_iff.mp hz
  set u : ℂ := z / (t : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, t, norm_ne_zero_iff.mpr hz0]
  have huz : u * (t : ℂ) = z := by
    simp only [u]; field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne']
  set f : ℂ → ℂ := fun ζ => deriv F (u * ζ)
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := by
    intro ζ hζ
    have h1 : u * ζ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_mul, hu_norm, one_mul]; exact hζ
    have hd := (deriv_differentiableOn hF).differentiableAt (isOpen_ball.mem_nhds h1)
    exact (hd.comp ζ (differentiableAt_id.const_mul u)).differentiableWithinAt
  have hf0 : f 0 = 1 := by simp [f, hF.2.2.1]
  have hf'0 : deriv f 0 = 0 := by
    have hd : HasDerivAt (deriv F) (deriv (deriv F) 0) (u * 0) := by
      simpa using (deriv_differentiableOn hF).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) |>.hasDerivAt
    have hc := hd.comp (0 : ℂ) (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul u)
    simpa [f, Function.comp_def, bloch_deriv_deriv_zero hF] using hc.deriv
  have hf_bnd : ∀ ζ ∈ ball 0 1, (1 - ‖ζ‖ ^ 2) * ‖f ζ‖ ≤ 1 := by
    intro ζ hζ
    have h1 : u * ζ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_mul, hu_norm, one_mul]; exact hζ
    have hb := hF.2.2.2 (u * ζ) h1
    rwa [norm_mul, hu_norm, one_mul] at hb
  suffices hge : (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3 ≤ (f (t : ℂ)).re by
    have hfz : f (t : ℂ) = deriv F z := by simp [f, huz]
    rwa [hfz] at hge
  have hρ_bound : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3 ≤ (f ((ρ : ℂ) * (t : ℂ))).re := by
    intro ρ hρ
    set zmap : ℂ → ℂ := fun w => ((Real.sqrt 3 / 4 : ℝ) : ℂ) * (1 - w)
    set g : ℂ → ℂ := fun w => ((3 + w) / 4) ^ 2 * f ((ρ : ℂ) * zmap w)
    obtain ⟨hg_diff, hg1, hg'_1, hg_sphere_lt, hg_ball_lt⟩ := bonk_aux_g_props hf_diff hf0 hf'0 hf_bnd hρ
    set w0 : ℝ := 1 - 4 * t / Real.sqrt 3
    have hw0_lt1 : w0 < 1 := by
      have : 0 < 4 * t / Real.sqrt 3 := by positivity
      linarith
    have hw0_gt_m1 : -1 < w0 := by
      have h1 : 4 * t / Real.sqrt 3 < 4 / 3 := by
        calc 4 * t / Real.sqrt 3 < 4 * (1 / Real.sqrt 3) / Real.sqrt 3 := by gcongr
          _ = 4 / 3 := by field_simp [hs3_pos.ne']; linarith [hs3_sq]
      linarith
    have hw0_ball : (w0 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hw0_gt_m1, hw0_lt1⟩
    have hu0 := bonk_cayley_re_nonneg hg_diff hg1 hg'_1 hg_sphere_lt hg_ball_lt hw0_ball
    have hx_ge := bonk_cayley_real_lower (hg_ball_lt (w0 : ℂ) hw0_ball) hw0_gt_m1 hw0_lt1 hu0
    have h1mt_pos : 0 < 1 - t / Real.sqrt 3 := by
      have : t / Real.sqrt 3 < 1 := by
        calc t / Real.sqrt 3 < (1 / Real.sqrt 3) / Real.sqrt 3 := by gcongr
          _ = 1 / 3 := by field_simp [hs3_pos.ne']; linarith [hs3_sq]
          _ < 1 := by norm_num
      linarith
    have hM_simp : (1 + 3 * w0) / (3 + w0) = (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) := by
      have h3w0 : 3 + w0 = 4 * (1 - t / Real.sqrt 3) := by simp only [w0]; ring
      have h13w0 : 1 + 3 * w0 = 4 * (1 - Real.sqrt 3 * t) := by
        simp only [w0]
        field_simp [hs3_pos.ne']
        nlinarith [hs3_sq]
      rw [h3w0, h13w0]
      field_simp [h1mt_pos.ne']
    have hzmap_w0 : zmap (w0 : ℂ) = (t : ℂ) := by
      simp only [zmap, w0]
      push_cast
      have hs3c : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_pos.ne'
      field_simp [hs3c]; ring
    have hpre_w0 : ((3 + (w0 : ℂ)) / 4) = ((1 - t / Real.sqrt 3 : ℝ) : ℂ) := by
      simp only [w0]; push_cast; ring
    have hgw0_re : (g (w0 : ℂ)).re = (1 - t / Real.sqrt 3) ^ 2 * (f ((ρ : ℂ) * (t : ℂ))).re := by
      simp only [g, hzmap_w0, hpre_w0]
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [hM_simp, hgw0_re] at hx_ge
    have hden_pos2 : 0 < (1 - t / Real.sqrt 3) ^ 2 := sq_pos_of_pos h1mt_pos
    calc (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3
        = ((1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3)) / (1 - t / Real.sqrt 3) ^ 2 := by
          field_simp [h1mt_pos.ne']
      _ ≤ (f ((ρ : ℂ) * (t : ℂ))).re := (div_le_iff₀ hden_pos2).mpr (by linarith)
  have ht_in : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have : 1 / Real.sqrt 3 < 1 := by
      rw [div_lt_one hs3_pos]; nlinarith [hs3_sq, hs3_pos]
    exact lt_trans ht_lt this
  have hf_cont : ContinuousAt (fun ρ : ℝ => (f ((ρ : ℂ) * (t : ℂ))).re) 1 := by
    have h1 : ContinuousAt f (((1 : ℝ) : ℂ) * (t : ℂ)) := by
      simpa using (hf_diff.differentiableAt (isOpen_ball.mem_nhds ht_in)).continuousAt
    have h2 : ContinuousAt (fun ρ : ℝ => (ρ : ℂ) * (t : ℂ)) 1 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (g := f) (f := fun ρ : ℝ => (ρ : ℂ) * (t : ℂ)) h1 h2)
  have htend : Tendsto (fun ρ : ℝ => (f ((ρ : ℂ) * (t : ℂ))).re) (𝓝[<] (1 : ℝ)) (𝓝 (f (t : ℂ)).re) := by
    have := hf_cont.continuousWithinAt (s := Iio (1 : ℝ))
    simpa [ContinuousWithinAt] using this
  exact ge_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact hρ_bound ρ hρ)


theorem bonk_re_deriv_pos {F : ℂ → ℂ} (hF : InBlochClass F)
    {z : ℂ} (hz : z ∈ ball 0 (1 / Real.sqrt 3)) : 0 < (deriv F z).re := by
  apply lt_of_lt_of_le _ (bonk_lower hF hz)
  have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ht := (lt_div_iff₀ hp).mp (mem_ball_zero_iff.mp hz)
  have h1 : 0 < 1 - Real.sqrt 3 * ‖z‖ := by linarith
  have h2 : 0 < 1 - ‖z‖ / Real.sqrt 3 := by
    rw [sub_pos, div_lt_one hp]
    exact lt_of_mul_lt_mul_right (by nlinarith) hp.le
  positivity

theorem noshiro_warschawski_injOn {F : ℂ → ℂ} (hF : InBlochClass F) :
    InjOn F (ball 0 (1 / Real.sqrt 3)) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  by_contra hne
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr0_lt1 : 1 / Real.sqrt 3 < 1 := by
    rw [div_lt_one hs3_pos]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  set d : ℂ := z₂ - z₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  set γ : ℝ → ℂ := fun s => z₁ + (s : ℂ) * d
  have hγ_in : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ball 0 (1 / Real.sqrt 3) := by
    intro s hs
    have hconv := convex_ball (0 : ℂ) (1 / Real.sqrt 3)
    have hcomb : γ s = (1 - s) • z₁ + s • z₂ := by
      simp only [γ, d, Complex.real_smul]; push_cast; ring
    rw [hcomb]
    exact hconv hz₁ hz₂ (sub_nonneg.mpr hs.2) hs.1 (by ring)
  set ψ : ℝ → ℝ := fun s => ((F (γ s) - F z₁) / d).re
  have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (deriv F (γ s)).re s := by
    intro s hs
    have hγb : γ s ∈ ball 0 1 := ball_subset_ball hr0_lt1.le (hγ_in s hs)
    have hF1 := (hF.1.differentiableAt (isOpen_ball.mem_nhds hγb)).hasDerivAt
    have hγ_c : HasDerivAt (fun w : ℂ => z₁ + w * d) d (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const d).const_add z₁
    have hcomp_c : HasDerivAt (fun w : ℂ => (F (z₁ + w * d) - F z₁) / d) (deriv F (γ s)) (s : ℂ) := by
      have h1 := ((hF1.comp (s : ℂ) hγ_c).sub_const (F z₁)).div_const d
      have hval : deriv F (γ s) * d / d = deriv F (γ s) := mul_div_cancel_right₀ _ hd_ne
      simpa only [Function.comp_def, hval] using h1
    have hcomp_r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hcomp_c.comp_ofReal
    simpa only [ψ, γ, Function.comp_def, Complex.reCLM_apply] using hcomp_r
  have hmono : StrictMonoOn ψ (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · exact fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hψ_deriv s (Ioo_subset_Icc_self hs)).deriv]
      exact bonk_re_deriv_pos hF (hγ_in s (Ioo_subset_Icc_self hs))
  have hlt : ψ 0 < ψ 1 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hψ0 : ψ 0 = 0 := by simp [ψ, γ]
  have hψ1 : ψ 1 = 0 := by simp [ψ, γ, d, hEq]
  linarith


lemma ball_subset_image_ball_of_sphere_bound {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    {r₀ : ℝ} (_hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hF_nc : ¬ (∃ w : ℂ, ∀ z ∈ ball 0 r₀, F z = w))
    {p : ℂ} (hp : p ∈ F '' ball 0 r₀)
    {R : ℝ} (hR_pos : 0 < R)
    (hbd : ∀ z ∈ sphere (0 : ℂ) r₀, R ≤ ‖F z - p‖) :
    ball p R ⊆ F '' ball 0 r₀ := by
  have hF_an : AnalyticOnNhd ℂ F (ball 0 r₀) :=
    (hF.mono (ball_subset_ball hr₀_lt.le)).analyticOnNhd isOpen_ball
  have hIm_open : IsOpen (F '' ball 0 r₀) :=
    (hF_an.is_constant_or_isOpen (convex_ball 0 r₀).isPreconnected).resolve_left hF_nc
      (ball 0 r₀) subset_rfl isOpen_ball
  have hcl_sub : closedBall (0 : ℂ) r₀ ⊆ ball 0 1 := fun z hz =>
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hr₀_lt)
  have hIm_cl_closed : IsClosed (F '' closedBall 0 r₀) :=
    ((isCompact_closedBall (0 : ℂ) r₀).image_of_continuousOn
      (hF.continuousOn.mono hcl_sub)).isClosed
  have hclos_sub : closure (F '' ball 0 r₀) ⊆ F '' closedBall 0 r₀ :=
    closure_minimal (image_mono ball_subset_closedBall) hIm_cl_closed
  have hdisj : Disjoint (ball p R) (F '' sphere 0 r₀) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨z, hz, rfl⟩
    rw [mem_ball_iff_norm] at hy
    linarith [hbd z hz]
  have hcompl_eq : ball p R \ (F '' ball 0 r₀) = ball p R \ closure (F '' ball 0 r₀) := by
    ext y
    constructor
    · rintro ⟨hy, hnot⟩
      refine ⟨hy, fun hcl => ?_⟩
      rcases hclos_sub hcl with ⟨z, hz_cl, rfl⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz_cl) with hlt | heq
      · exact hnot ⟨z, mem_ball_zero_iff.mpr hlt, rfl⟩
      · exact Set.disjoint_left.mp hdisj hy ⟨z, mem_sphere_zero_iff_norm.mpr heq, rfl⟩
    · rintro ⟨hy, hnot⟩
      exact ⟨hy, fun hmem => hnot (subset_closure hmem)⟩
  have hconn : IsPreconnected (ball p R) := (convex_ball p R).isPreconnected
  have hU1_open : IsOpen (F '' ball 0 r₀) := hIm_open
  have hU2_open : IsOpen (closure (F '' ball 0 r₀))ᶜ := isClosed_closure.isOpen_compl
  have hcov : ball p R ⊆ (F '' ball 0 r₀) ∪ (closure (F '' ball 0 r₀))ᶜ := by
    intro y hy
    by_cases hm : y ∈ F '' ball 0 r₀
    · exact Or.inl hm
    · right
      have hy_diff : y ∈ ball p R \ closure (F '' ball 0 r₀) := by
        rw [← hcompl_eq]; exact ⟨hy, hm⟩
      exact hy_diff.2
  have hdisj_U : ball p R ∩ ((F '' ball 0 r₀) ∩ (closure (F '' ball 0 r₀))ᶜ) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hm hnc; exact hnc (subset_closure hm)
  have hnonempty1 : (ball p R ∩ (F '' ball 0 r₀)).Nonempty :=
    ⟨p, mem_ball_self hR_pos, hp⟩
  by_contra hnsub
  rw [not_subset] at hnsub
  rcases hnsub with ⟨q, hq_ball, hq_not⟩
  have hq_u2 : q ∈ (closure (F '' ball 0 r₀))ᶜ := by
    have hq_diff : q ∈ ball p R \ closure (F '' ball 0 r₀) := by
      rw [← hcompl_eq]; exact ⟨hq_ball, hq_not⟩
    exact hq_diff.2
  have hnonempty2 : (ball p R ∩ (closure (F '' ball 0 r₀))ᶜ).Nonempty := ⟨q, hq_ball, hq_u2⟩
  have hinter := hconn (F '' ball 0 r₀) (closure (F '' ball 0 r₀))ᶜ hU1_open hU2_open hcov
    hnonempty1 hnonempty2
  rcases hinter with ⟨y, hy⟩
  rw [hdisj_U] at hy
  exact hy

end C57a
