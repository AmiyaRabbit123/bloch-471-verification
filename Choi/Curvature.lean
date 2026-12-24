module

public import Choi.Slopes
public import Choi.CurvatureData
public import Mathlib.Analysis.Complex.AbsMax

/- Use exact polygon inequalities instead of dividing by cos(pi/16). -/
@[expose] public section
noncomputable section
open C57a Metric
open scoped ComplexConjugate
namespace Choi
open ExactDual

private lemma octant {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (h₀ : x ≤ 68.5)
    (h₁ : 0.923 * x + 0.382 * y ≤ 68.5) (h₂ : 0.707 * (x+y) ≤ 68.5) :
    x^2 + y^2 ≤ 70^2 := by
  have hx := hy.trans hxy
  rcases le_total y (0.2*x) with h | h
  · nlinarith [sq_le_sq₀ hy (by positivity : 0 ≤ 0.2*x) |>.mpr h, sq_le_sq₀ hx
      (by norm_num : (0 : ℝ) ≤ 68.5) |>.mpr h₀]
  rcases le_total y (0.66*x) with h' | h'
  · have e := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')
    have f := (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 68.5)).mpr h₁
    nlinarith [mul_nonneg hx hy, mul_nonneg hx (sub_nonneg.mpr h'), sq_nonneg x]
  · have e := mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hxy)
    have f := (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 68.5)).mpr h₂
    nlinarith [mul_nonneg hx hy, mul_nonneg hx (sub_nonneg.mpr h'), sq_nonneg x]

private lemma polygon {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 68.5) (hy' : y ≤ 68.5)
    (h₁ : 0.923*x + 0.382*y ≤ 68.5) (h₂ : 0.707*(x+y) ≤ 68.5)
    (h₃ : 0.382*x + 0.923*y ≤ 68.5) : x^2 + y^2 ≤ 70^2 := by
  rcases le_total y x with h | h
  · exact octant hy h hx' h₁ h₂
  rw [add_comm]
  exact octant hx h hy' (by linarith) (by linarith)

private lemma direction (v : Dual) (a b : ℤ) (hv : v.verify (-68500) = true)
    (hs : v.second = true) (hr : v.s = R) (ht : v.t = ⟨-a,-b⟩) (hn : v.n = ⟨0,0⟩)
    {G : ℂ → ℂ} (hg : InBlochClass G) :
    (a : ℝ) * (deriv (deriv (deriv G)) R1).re + b * |(deriv (deriv (deriv G)) R1).im| ≤
      68.5 * 131072000 := by
  have he : v.q = R1 := by rw [Dual.q,hr]; norm_num [R,D,R1]
  have ht' : v.t.point = (⟨-(a : ℝ)/131072000, -(b : ℝ)/131072000⟩ : ℂ) := by
    rw [ht]; apply Complex.ext <;> norm_num [Pair.point, Pair.val, D, Complex.div_re,
      Complex.div_im, Complex.normSq_apply]
  have hn' : v.n.point = 0 := by
    rw [hn, Pair.point, show (⟨0,0⟩ : Pair).val = 0 by apply Complex.ext <;> simp [Pair.val], zero_div]
  have h₁ := v.sound hv hg
  have h₂ := v.sound hv (reflect_bloch hg)
  simp [he,ht',hn',Dual.ord,hs,Order.eval,Complex.mul_re] at h₁ h₂
  rw [abs_eq_max_neg, max_def]
  split <;> linarith

theorem curvature_real {G : ℂ → ℂ} (hg : InBlochClass G) : ‖deriv (deriv (deriv G)) R1‖ ≤ 70 := by
  have h₀ := direction dir0 131072000 0 dir0_verified rfl rfl rfl rfl hg
  have h₁ := direction dir1 121094738 50159083 dir1_verified rfl rfl rfl rfl hg
  have h₂ := direction dir2 92681900 92681900 dir2_verified rfl rfl rfl rfl hg
  have h₃ := direction dir3 50159083 121094738 dir3_verified rfl rfl rfl rfl hg
  have h₄ := direction dir4 0 131072000 dir4_verified rfl rfl rfl rfl hg
  have h₅ := direction dir5 (-50159083) 121094738 dir5_verified rfl rfl rfl rfl hg
  have h₆ := direction dir6 (-92681900) 92681900 dir6_verified rfl rfl rfl rfl hg
  have h₇ := direction dir7 (-121094738) 50159083 dir7_verified rfl rfl rfl rfl hg
  have h₈ := direction dir8 (-131072000) 0 dir8_verified rfl rfl rfl rfl hg
  generalize deriv (deriv (deriv G)) R1 = w at *
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, ← sq_abs w.re, ← sq_abs w.im]
  have hy := abs_nonneg w.im
  apply polygon (abs_nonneg _) hy
  · rw [abs_le]; constructor <;> linarith
  · linarith
  all_goals rcases le_total 0 w.re with h | h
  all_goals first | rw [abs_of_nonneg h]; linarith | rw [abs_of_nonpos h]; linarith

theorem curvature_bound {G : ℂ → ℂ} (hg : InBlochClass G) {z : ℂ} (hz : ‖z‖ ≤ R1) :
    ‖deriv (deriv (deriv G)) z‖ ≤ 70 := by
  have hp := a_pos.trans a_small
  have hr : R1 < 1 := by norm_num [R1]
  have hd := ((deriv_differentiableOn hg).deriv isOpen_ball).deriv isOpen_ball
  have hc : DiffContOnCl ℂ (deriv (deriv (deriv G))) (ball (0 : ℂ) R1) := by
    refine ⟨hd.mono (ball_subset_ball hr.le), hd.continuousOn.mono ?_⟩
    rw [closure_ball _ hp.ne']
    exact closedBall_subset_ball hr
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc _
    (by rw [closure_ball _ hp.ne']; exact mem_closedBall_zero_iff.mpr hz)
  intro w hw
  rw [frontier_ball _ hp.ne', mem_sphere_zero_iff_norm] at hw
  have ha : ‖w / (R1 : ℂ)‖ = 1 := by
    rw [norm_div, hw, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']
  have hn := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have hm : (R1 : ℂ) ∈ ball (0 : ℂ) 1 := devTerm.inside
  have hb := curvature_real (rescale_bloch hg hn ha.le)
  rwa [scale_third hg hn ha.le hm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
    norm_mul, norm_mul, ha, mul_one, mul_one] at hb

end Choi
