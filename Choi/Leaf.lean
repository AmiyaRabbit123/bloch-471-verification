module

public import Choi.Tails

/- Choi, Sections 7 and 9. This interprets exact real inequalities, not the
   floating-point program producing interval enclosures of the inputs. -/
@[expose] public section
noncomputable section
open C57a Complex Metric Finset
namespace Choi

def rho : ℝ := 471 / 1000

lemma disk_projection {z u : ℂ} (hu : ‖u‖ ≤ 1) : (u*z).re ≤ ‖z‖ := by
  calc
    _ ≤ ‖u*z‖ := Complex.re_le_norm _
    _ ≤ 1 * ‖z‖ := by rw [norm_mul]; gcongr
    _ = _ := one_mul _

/-- Sample rows can be included as `Order.val` terms and a constant -kappa. -/
def sample (z u : ℂ) (κ : ℝ) (hz : z ∈ ball (0 : ℂ) 1) : Term :=
  ⟨.val, z, Complex.ofReal (κ * (1 - ‖z‖ ^ 2)) * u, hz⟩

theorem sample_nonpos {G : ℂ → ℂ} (hg : InBlochClass G) {z u : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hu : ‖u‖ ≤ 1) {κ : ℝ} (hk : 0 ≤ κ) :
    ((sample z u κ hz).c * deriv G z).re - κ ≤ 0 := by
  have h := mem_ball_zero_iff.mp hz
  have h' : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  simp only [sample, mul_assoc, Complex.re_ofReal_mul, sub_nonpos]
  calc
    _ ≤ κ * ((1 - ‖z‖ ^ 2) * ‖deriv G z‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (disk_projection hu) h') hk
    _ ≤ κ * 1 := mul_le_mul_of_nonneg_left (hg.2.2.2 z hz) hk
    _ = κ := mul_one _

theorem weighted_rows {α : Type} (r : Finset α) (y x : α → ℝ)
    (hy : ∀ i ∈ r, 0 ≤ y i) (hx : ∀ i ∈ r, x i ≤ 0) :
    ∑ i ∈ r, y i * x i ≤ 0 :=
  sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hy i hi) (hx i hi)

lemma slack_lower {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 2 * rho) (b : ℝ) :
    min b 0 * (2 * rho) ≤ b * e := by
  rcases le_total b 0 with hb | hb
  · rw [min_eq_left hb]; exact mul_le_mul_of_nonpos_left he' hb
  · rw [min_eq_right hb, zero_mul]; exact mul_nonneg hb he

variable {ι η : Type} (s : Finset ι) (t : ι → Term) (b : Finset η) (coeff : η → ℝ)

def margin (L : ℕ) (C : ℂ) (Λ offset : ℝ) : ℝ :=
  lower s t L - ‖C‖ * rho + (∑ i ∈ b, min (coeff i) 0 * (2 * rho)) - Λ * rho + offset

/-- The scalar contradiction used by leafLB, after the rows have been
    collected. The slacks e_i need not be independent. -/
theorem leaf_exclusion {G : ℂ → ℂ} (hg : InBlochClass G) (L : ℕ)
    (hr : ∀ i ∈ s, (t i).d.ratio ‖(t i).p‖ L < 1)
    {c C : ℂ} {Λ R offset : ℝ} (e : η → ℝ) (hc : ‖c‖ ≤ rho)
    (hΛ : 0 ≤ Λ) (hR : R ≤ rho) (he : ∀ i ∈ b, 0 ≤ e i ∧ e i ≤ 2 * rho)
    (rows : (linear s t G).re + (C*c).re + (∑ i ∈ b, coeff i * e i) - Λ * R + offset ≤ 0)
    (pos : 0 < margin s t b coeff L C Λ offset) : False := by
  have h₁ := certificate_explicit s t hg L hr
  have h₂ := (abs_le.mp (Complex.abs_re_le_norm (C*c))).1
  rw [norm_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left hc (norm_nonneg C)
  have h₄ := mul_le_mul_of_nonneg_left hR hΛ
  have h₅ := sum_le_sum (s := b) fun i hi => slack_lower (he i hi).1 (he i hi).2 (coeff i)
  unfold margin at pos
  linarith

end Choi
