module

public import Choi.GridTail
public import Choi.SlopeData

/- Section 8: three radii suffice for the close-zero lower bounds. -/
@[expose] public section
noncomputable section
open C57a Metric Filter Topology
namespace Choi
open ExactDual

variable {G : ℂ → ℂ} {a z : ℂ}

theorem scale_second (hg : InBlochClass G) (ha : a ≠ 0) (hu : ‖a‖ ≤ 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (deriv (rescale G a)) z = deriv (deriv G) (a*z) * a := by
  have he : deriv (rescale G a) =ᶠ[𝓝 z] fun w => deriv G (a*w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (rescale_hasDerivAt hg ha hu hw).deriv
  have hm : a*z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hu).trans_lt (mem_ball_zero_iff.mp hz)
  have hd := ((deriv_differentiableOn hg).differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
  have hl : HasDerivAt (fun w : ℂ => a*w) a z := by simpa using (hasDerivAt_id z).const_mul a
  rw [he.deriv_eq]
  exact (hd.comp z hl).deriv

theorem scale_third (hg : InBlochClass G) (ha : a ≠ 0) (hu : ‖a‖ ≤ 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (deriv (deriv (rescale G a))) z = deriv (deriv (deriv G)) (a*z) * a * a := by
  have he : deriv (deriv (rescale G a)) =ᶠ[𝓝 z] fun w => deriv (deriv G) (a*w) * a := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact scale_second hg ha hu hw
  have hm : a*z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hu).trans_lt (mem_ball_zero_iff.mp hz)
  have hd := (((deriv_differentiableOn hg).deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds hm)).hasDerivAt
  have hl : HasDerivAt (fun w : ℂ => a*w) a z := by simpa using (hasDerivAt_id z).const_mul a
  rw [he.deriv_eq]
  exact ((hd.comp z hl).mul_const a).deriv

def SlopeAt (r p : ℝ) : Prop := ∀ H : ℂ → ℂ, InBlochClass H → deriv H r = 0 →
  p ≤ -(deriv (deriv H) r).re

lemma slope_of_dual (v : Dual) {p : ℤ} (hv : v.verify p = true) (hs : v.second = false)
    (ht : v.t = ⟨-131072000,0⟩) : SlopeAt v.q ((p : ℝ) / 1000) := by
  intro H hH hd
  have hc := v.sound hv hH
  have he : v.t.point = -1 := by
    rw [ht]; apply Complex.ext <;> norm_num [Pair.point, Pair.val, D, Complex.div_re,
      Complex.div_im, Complex.normSq_apply]
  simpa [hd,he,Dual.ord,hs,Order.eval] using hc

def rInner : ℝ := 651108 / 2^20
def rMid : ℝ := 677732 / 2^20

theorem slope_inner : SlopeAt rInner 4 := by
  have h := slope_of_dual ExactDual.inner inner_verified rfl rfl
  rw [show ExactDual.inner.q = rInner by change (81388500 : ℝ) / D = _; norm_num [rInner,D]] at h
  norm_num at h
  exact h

theorem slope_mid : SlopeAt rMid (28/10) := by
  have h := slope_of_dual middle middle_verified rfl rfl
  rw [show middle.q = rMid by change (84716500 : ℝ) / D = _; norm_num [rMid,D]] at h
  convert h using 1; norm_num

theorem slope_outer : SlopeAt R1 (209/100) := by
  have h := slope_of_dual outer outer_verified rfl rfl
  rw [show outer.q = R1 by change (86507500 : ℝ) / D = _; norm_num [R1,D]] at h
  convert h using 1; norm_num

theorem critical_min (hg : InBlochClass G) (hd : deriv G z = 0) : a₀ ≤ ‖z‖ := by
  by_contra! h
  have hp := bonk_re_deriv_pos hg (mem_ball_zero_iff.mpr h)
  simp [hd] at hp

theorem slope_scaled {r p : ℝ} (hs : SlopeAt r p) (hr : r < 1) (hg : InBlochClass G)
    (hz : ‖z‖ ≤ r) (hd : deriv G z = 0) : p ≤ -((z / (r : ℂ)) * deriv (deriv G) z).re := by
  have hpos := a_pos.trans_le (critical_min hg hd)
  have hp := hpos.trans_le hz
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have ha := div_ne_zero (norm_pos_iff.mp hpos) hn
  have hu : ‖z / (r : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]; exact (div_le_one hp).mpr hz
  have hm : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hp.le]; exact hr
  have hb := hs _ (rescale_bloch hg ha hu) (by
    rw [(rescale_hasDerivAt hg ha hu hm).deriv, div_mul_cancel₀ _ hn, hd])
  rwa [scale_second hg ha hu hm, div_mul_cancel₀ _ hn, mul_comm] at hb

theorem slope_norm {r p : ℝ} (hs : SlopeAt r p) (hr : r < 1) (hg : InBlochClass G)
    (hz : ‖z‖ ≤ r) (hd : deriv G z = 0) : p ≤ ‖deriv (deriv G) z‖ := by
  have hp := (a_pos.trans_le (critical_min hg hd)).trans_le hz
  have h := slope_scaled hs hr hg hz hd
  rw [← Complex.neg_re] at h
  apply (h.trans (Complex.re_le_norm _)).trans
  rw [norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp).mpr hz)

theorem critical_slope (hg : InBlochClass G) (hz : ‖z‖ ≤ R1) (hd : deriv G z = 0) :
    ((z / (‖z‖ : ℂ)) * deriv (deriv G) z).re < 0 := by
  have h := slope_scaled slope_outer (by norm_num [R1]) hg hz hd
  rw [div_mul_eq_mul_div, Complex.div_ofReal_re] at h ⊢
  apply div_neg_of_neg_of_pos _ (a_pos.trans_le (critical_min hg hd))
  by_contra! hn
  linarith [div_nonneg hn (a_pos.trans a_small).le]

end Choi
