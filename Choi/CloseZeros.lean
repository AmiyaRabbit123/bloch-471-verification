module

public import Choi.Curvature

/- Choi, Lemma 8.4. A quadratic barrier gives the factor 1/2 in Taylor's
   remainder, and a three-interval cover suffices for the angular estimate. -/
@[expose] public section
noncomputable section
open C57a Real Metric Set
namespace Choi

variable {G : ℂ → ℂ} {z u : ℂ}

theorem derivative_remainder (hg : InBlochClass G) (hz : ‖z‖ ≤ R1) (hu : ‖u‖ ≤ R1) :
    ‖deriv G u - deriv G z - deriv (deriv G) z * (u-z)‖ ≤ 35 * ‖u-z‖^2 := by
  let d := u-z
  let w := fun t : ℂ => z + t*d
  let f := fun t : ℂ => deriv G (w t) - deriv G z - deriv (deriv G) z * (t*d)
  let f' := fun t : ℝ => (deriv (deriv G) (w t) - deriv (deriv G) z) * d
  have hsub : closedBall (0 : ℂ) R1 ⊆ ball 0 1 := closedBall_subset_ball (by norm_num [R1])
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : w t ∈ closedBall (0 : ℂ) R1 := by
    have h := (convex_closedBall (0 : ℂ) R1) (mem_closedBall_zero_iff.mpr hz)
      (mem_closedBall_zero_iff.mpr hu) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    simp only [w,d,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun s : ℝ => f s) (f' t) t := by
    apply HasDerivAt.comp_ofReal
    have h := ((deriv_differentiableOn hg).differentiableAt
      (isOpen_ball.mem_nhds (hsub (hw t ht)))).hasDerivAt
    have hd : HasDerivAt (fun s : ℂ => s*d) d (t : ℂ) := by simpa using (hasDerivAt_id (t : ℂ)).mul_const d
    have he : HasDerivAt w d (t : ℂ) := hd.const_add z
    rw [show f' t = _ from sub_mul _ _ _]
    exact ((h.comp (t : ℂ) he).sub_const _).sub (hd.const_mul _)
  have hb (t : ℝ) : HasDerivAt (fun x : ℝ => 35 * ‖d‖^2 * x^2) (70 * ‖d‖^2 * t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (35 * ‖d‖^2) using 1
    norm_num; ring
  have hb' (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖f' t‖ ≤ 70 * ‖d‖^2 * t := by
    have hl := (convex_closedBall (0 : ℂ) R1).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => ((deriv_differentiableOn hg).deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (hsub hy))) (fun _ hy => curvature_bound hg (mem_closedBall_zero_iff.mp hy))
      (mem_closedBall_zero_iff.mpr hz) (hw t (Ico_subset_Icc_self ht))
    rw [show w t - z = (t : ℂ)*d from add_sub_cancel_left _ _, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1] at hl
    unfold f'; rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right hl (norm_nonneg d)).trans
    exact le_of_eq (by ring)
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [f,w]) hb hb' (right_mem_Icc.mpr zero_le_one)
  simpa [f,w,d] using hh

theorem critical_distance (hg : InBlochClass G) (hne : z ≠ u) (hz : ‖z‖ ≤ R1) (hu : ‖u‖ ≤ R1)
    (h : deriv G z = 0) (h' : deriv G u = 0) : ‖deriv (deriv G) z‖ ≤ 35 * ‖u-z‖ := by
  have he := derivative_remainder hg hz hu
  rw [h,h',sub_zero,zero_sub,norm_neg,norm_mul,sq,← mul_assoc] at he
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))

private lemma small_angle {x : ℝ} (hx : |x| ≤ delta₀) : 1 - cos x ≤ 0.00385 := by
  have hp : π ≤ 3.15 := by
    by_contra! h
    have hs := sin_le_sin_of_le_of_le_pi_div_two (x := 0.525) (y := π/6)
      (by linarith) (by linarith) (by linarith)
    rw [sin_pi_div_six] at hs
    have hb := (abs_le.mp (sin_bound (x := 0.525) (by norm_num))).1
    norm_num at hb
    linarith
  have ht : |x| ≤ 0.0875 := by unfold delta₀ ticks at hx; linarith
  have h₁ := (abs_le.mp (cos_bound (x := x) (by linarith))).1
  have h₂ : |x|^4 ≤ (0.0875 : ℝ)^4 := by gcongr
  have h₃ : |x|^2 ≤ (0.0875 : ℝ)^2 := by gcongr
  rw [sq_abs] at h₃
  linarith

lemma chord_bound (hz : ‖z‖ ≤ ‖u‖) (hu : ‖u‖ ≤ R1) (ha : separation z.arg u.arg ≤ delta₀) :
    ‖u-z‖^2 ≤ (R1-‖z‖)^2 + 2*R1*R1*0.00385 := by
  have hh := small_angle ha
  rw [Angle.cos_toReal, ← Angle.coe_sub, Angle.cos_coe] at hh
  rw [norm_sub_rev, Complex.norm_sub_sq_eq_norm_sq_add_norm_sq_sub]
  calc
    _ = (‖u‖-‖z‖)^2 + 2*‖z‖*‖u‖*(1 - cos (z.arg-u.arg)) := by ring
    _ ≤ _ := by
      have hp := a_pos.trans a_small
      have := sub_nonneg.mpr hz
      have := sub_nonneg.mpr (cos_le_one (z.arg-u.arg))
      have := hz.trans hu
      gcongr

private theorem ordered_close (hg : InBlochClass G) (hne : z ≠ u) (hz : ‖z‖ ≤ ‖u‖) (hu : ‖u‖ ≤ R1)
    (h : deriv G z = 0) (h' : deriv G u = 0) : delta₀ < separation z.arg u.arg := by
  by_contra! ha
  have hc := chord_bound hz hu ha
  have hd := critical_distance hg hne (hz.trans hu) hu h h'
  have hl : 0.577 ≤ ‖z‖ := by
    apply le_trans _ (critical_min hg h)
    nlinarith [a_sq,a_pos]
  have step (r p lo : ℝ) (hs : SlopeAt r p) (hr : r < 1) (hrz : ‖z‖ ≤ r)
      (hlo : lo ≤ ‖z‖) (hp : 0 ≤ p) (hh : 35^2 * ((R1-lo)^2 + 2*R1*R1*0.00385) < p^2) : False := by
    have he := (slope_norm hs hr hg hrz h).trans hd
    have hq : p^2 ≤ (35 * ‖u-z‖)^2 := by gcongr
    have hb : (R1-‖z‖)^2 ≤ (R1-lo)^2 := by have := sub_nonneg.mpr (hz.trans hu); gcongr
    nlinarith only [hc,hq,hb,hh]
  rcases le_total ‖z‖ rInner with hi | hi
  · exact step _ _ _ slope_inner (by norm_num [rInner]) hi hl (by norm_num) (by norm_num [R1])
  rcases le_total ‖z‖ rMid with hm | hm
  · exact step _ _ _ slope_mid (by norm_num [rMid]) hm hi (by norm_num) (by norm_num [R1,rInner])
  exact step _ _ _ slope_outer (by norm_num [R1]) (hz.trans hu) hm (by norm_num) (by norm_num [R1,rMid])

theorem close_zeros (hg : InBlochClass G) (hne : z ≠ u) (hz : ‖z‖ ≤ R1) (hu : ‖u‖ ≤ R1)
    (h : deriv G z = 0) (h' : deriv G u = 0) : delta₀ < separation z.arg u.arg := by
  rcases le_total ‖z‖ ‖u‖ with hl | hl
  · exact ordered_close hg hne hl hu h h'
  rw [separation_comm]
  exact ordered_close hg hne.symm hl hz h' h

end Choi
