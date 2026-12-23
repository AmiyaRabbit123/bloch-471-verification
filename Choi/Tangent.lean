module

public import Choi.Analysis

/- A direct factorization gives the tangent estimate even at d = 0. -/
@[expose] public section
noncomputable section
open Real
namespace Choi

def omegaVal (r d : ℝ) := 2 * √d * (3*r-d) / √(3*r)
def slopeVal (r u : ℝ) := 3 * (r-u) / (√u * √(3*r))

theorem tangent_majorant {r d u : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hu : 0 < u) :
    omegaVal r d ≤ omegaVal r u + slopeVal r u * (d-u) := by
  have h : 0 ≤ (√d - √u)^2 * (3*r + 2*√d*√u + (√u)^2) := by positivity
  unfold omegaVal slopeVal
  field_simp
  conv_rhs => rw [← Real.sq_sqrt hu.le, ← Real.sq_sqrt hd]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  conv_lhs => rw [← Real.sq_sqrt hd]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  linarith

/-- Corollary 6.2, given the metric estimate and d_G(z') <= e. -/
theorem typeB_tangent {r d u e s v : ℝ} (hd : 0 ≤ d) (hde : d ≤ e)
    (hu : 0 < u) (hur : u < r) (hs : s^2 < 1)
    (metric : (1-s^2)*v ≤ omegaVal r d) :
    v ≤ (omegaVal r u - slopeVal r u * u) / (1-s^2) + slopeVal r u / (1-s^2) * e := by
  have hr := hu.trans hur
  have hp : 0 ≤ slopeVal r u := by
    unfold slopeVal
    have := sub_pos.mpr hur
    positivity
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ (sub_pos.mpr hs)]
  linarith [tangent_majorant hr hd hu, mul_le_mul_of_nonneg_left hde hp]

end Choi
