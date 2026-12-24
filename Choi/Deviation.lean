module

public import Choi.CaseI
public import Mathlib.Analysis.Calculus.Deriv.Star

/- Section 8. A complex contraction rotates a critical point onto the
   positive real axis while moving its radius out to the certificate grid. -/
@[expose] public section
noncomputable section
open C57a Real Metric
open scoped ComplexConjugate
namespace Choi

def rescale (G : ℂ → ℂ) (a w : ℂ) := G (a * w) / a

variable {G : ℂ → ℂ} {a z : ℂ}

private lemma contraction_norm (ha : ‖a‖ ≤ 1) (w : ℂ) : ‖a * w‖ ≤ ‖w‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg w) ha

theorem rescale_hasDerivAt (hg : InBlochClass G) (ha : a ≠ 0) (ha' : ‖a‖ ≤ 1)
    (hz : z ∈ ball (0 : ℂ) 1) : HasDerivAt (rescale G a) (deriv G (a * z)) z := by
  have haz := mem_ball_zero_iff.mpr ((contraction_norm ha' z).trans_lt (mem_ball_zero_iff.mp hz))
  have hd := (hg.1.differentiableAt (isOpen_ball.mem_nhds haz)).hasDerivAt
  have h : HasDerivAt (fun w : ℂ => a * w) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  unfold rescale
  simpa only [Function.comp_apply, mul_div_cancel_right₀ _ ha] using (hd.comp z h).div_const a

theorem rescale_bloch (hg : InBlochClass G) (ha : a ≠ 0) (ha' : ‖a‖ ≤ 1) :
    InBlochClass (rescale G a) := by
  have hd := fun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) => rescale_hasDerivAt hg ha ha' hw
  refine ⟨fun _ hw => (hd hw).differentiableAt.differentiableWithinAt,
    by simp [rescale, hg.2.1], ?_, ?_⟩
  · rw [(hd (mem_ball_self one_pos)).deriv, mul_zero, hg.2.2.1]
  intro w hw
  have hn := contraction_norm ha' w
  rw [(hd hw).deriv]
  apply le_trans _ (hg.2.2.2 _ (mem_ball_zero_iff.mpr (hn.trans_lt (mem_ball_zero_iff.mp hw))))
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (by gcongr) _) (norm_nonneg _)

theorem reflect_bloch (hg : InBlochClass G) : InBlochClass (conj ∘ G ∘ conj) := by
  have hm : ∀ w ∈ ball (0 : ℂ) 1, conj w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    simpa [mem_ball_zero_iff] using hw
  refine ⟨?_, by simp [hg.2.1], by simp [hg.2.2.1], ?_⟩
  · intro w hw
    exact (differentiableAt_conj_conj_iff.mpr
      (hg.1.differentiableAt (isOpen_ball.mem_nhds (hm w hw)))).differentiableWithinAt
  · intro w hw
    simpa using hg.2.2.2 _ (hm w hw)

/-- The coefficient of `G(R1)` in the lower-bound form of `devA`.
    Its real projection is minus the imaginary part after rotation by -5.5°. -/
def devCoeff : ℂ := (⟨sin (11 * π / 360), cos (11 * π / 360)⟩ : ℂ) / (R1 : ℂ)

private lemma arg_upper {w : ℂ}
    (h : 0 ≤ ((⟨sin (11 * π / 360), cos (11 * π / 360)⟩ : ℂ) * w).re) :
    w.arg ≤ 11 * π / 360 := by
  by_contra! ha
  have hw : w ≠ 0 := by
    rintro rfl
    rw [Complex.arg_zero] at ha
    linarith [pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ha)
    (show w.arg - 11 * π / 360 < π by linarith [Complex.arg_le_pi w,pi_pos])
  have hp := mul_pos (norm_pos_iff.mpr hw) hs
  rw [sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, Complex.norm_mul_sin_arg,
    Complex.norm_mul_cos_arg] at hp
  rw [Complex.mul_re] at h
  change 0 ≤ sin (11 * π / 360) * w.re - cos (11 * π / 360) * w.im at h
  linarith

/-- A *single* one-sided linear inequality at the positive real grid endpoint
    suffices for the two-sided angular estimate throughout the closed disk. -/
theorem typeADeviation_of_devA (hg : InBlochClass G)
    (hcert : ∀ H : ℂ → ℂ, InBlochClass H → deriv H R1 = 0 → 0 ≤ (devCoeff * H R1).re) :
    TypeADeviation G := by
  intro z hz hd
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hg.2.2.1.symm.trans hd)
  have hp : 0 < R1 := a_pos.trans a_small
  have hr : (R1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hin : (R1 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hp.le]
    norm_num [R1]
  let u := z / (R1 : ℂ)
  have hu := div_ne_zero hz0 hr
  have hu' : ‖u‖ ≤ 1 := by
    rw [show u = z / (R1 : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
    exact (div_le_one hp).mpr hz
  have he : u * (R1 : ℂ) = z := div_mul_cancel₀ _ hr
  let H := rescale G u
  have hb := rescale_bloch hg hu hu'
  have hf : deriv H R1 = 0 := by
    rw [show H = rescale G u from rfl, (rescale_hasDerivAt hg hu hu' hin).deriv, he, hd]
  have hv : H R1 / (R1 : ℂ) = G z / z := by
    change G (u * R1) / u / (R1 : ℂ) = _
    rw [he, div_div, he]
  have hupper : ∀ F : ℂ → ℂ, InBlochClass F → deriv F R1 = 0 →
      (F R1 / (R1 : ℂ)).arg ≤ 11 * π / 360 := by
    intro F hF hF'
    apply arg_upper
    simpa only [devCoeff, div_mul_eq_mul_div, mul_div_assoc] using hcert F hF hF'
  have h₁ := hupper H hb hf
  have h₂ := hupper (conj ∘ H ∘ conj) (reflect_bloch hb) (by simp [hf])
  have he' : (conj ∘ H ∘ conj) R1 / (R1 : ℂ) = conj (H R1 / (R1 : ℂ)) := by simp
  rw [he', Complex.arg_conj] at h₂
  rw [← hv, abs_le]
  exact ⟨by split at h₂ <;> linarith [pi_pos],h₁⟩

end Choi
