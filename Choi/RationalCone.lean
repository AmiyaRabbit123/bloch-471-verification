module

public import Choi.Constants

/- Choi, Section 8. P.Zeng with OpenAI Codex, CC BY-NC-SA 4.0.
   Use a slightly narrower cone so the dual computation needs no trigonometry. -/
@[expose] public section
noncomputable section
open C57a Real Metric
open scoped ComplexConjugate
namespace Choi

def coneCoeff : ℂ := ⟨144 / 1000, 1508 / 1000⟩
def coneTerm : Term := ⟨.prim, R1, coneCoeff, devTerm.inside⟩

private lemma cone_slope : 36 / 377 * cos (11 * π / 360) ≤ sin (11 * π / 360) := by
  have hp : 0.784 ≤ π / 4 := by
    by_contra! h
    have h₁ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [one_le_pi_div_two]) h.le
    rw [sin_pi_div_four] at h₁
    have h₂ := (abs_le.mp (sin_bound (x := 0.784) (by norm_num))).2
    norm_num at h₂
    have h₃ : (1.414 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    linarith
  have h := (abs_le.mp (sin_bound (x := 0.0958) (by norm_num))).1
  norm_num at h
  apply le_trans _ (sin_le_sin_of_le_of_le_pi_div_two (x := 0.0958)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith))
  linarith [cos_le_one (11 * π / 360)]

theorem cone_implies_dev {w : ℂ} (h : 0 ≤ (coneCoeff * w).re)
    (h' : 0 ≤ (coneCoeff * conj w).re) : 0 ≤ (devCoeff * w).re := by
  simp only [coneCoeff, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h h'
  have hx : 0 ≤ w.re := by linarith
  have hy : w.im ≤ 36 / 377 * w.re := by linarith
  have hc : 0 ≤ cos (11 * π / 360) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [devCoeff, div_mul_eq_mul_div, Complex.div_ofReal_re, Complex.mul_re]
  apply div_nonneg _ (a_pos.trans a_small).le
  apply sub_nonneg.mpr
  exact (mul_le_mul_of_nonneg_left hy hc).trans (by
    rw [← mul_assoc, mul_comm (cos _)]
    exact mul_le_mul_of_nonneg_right cone_slope hx)

theorem typeADeviation_of_cone {ι : Type} [Fintype ι] (rows : ι → SampleRow) (ν : ℂ)
    {G : ℂ → ℂ} (hg : InBlochClass G) (L : ℕ)
    (h : 0 ≤ constLower rows coneTerm ν L) : TypeADeviation G := by
  have hb : ∀ H : ℂ → ℂ, InBlochClass H → deriv H R1 = 0 → 0 ≤ (coneCoeff * H R1).re := by
    intro H hH hd
    have he : 0 ≤ (coneCoeff * H R1 + ν * deriv H R1).re :=
      h.trans (constLower_le rows coneTerm ν hH L (mem_ball_zero_iff.mp coneTerm.inside))
    simpa [hd] using he
  apply typeADeviation_of_devA hg
  intro H hH hd
  apply cone_implies_dev (hb H hH hd)
  simpa using hb (conj ∘ H ∘ conj) (reflect_bloch hH) (by simp [hd])

end Choi
