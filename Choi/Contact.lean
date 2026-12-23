module

public import Choi.Origin

/- Section 5. Keep the point on the ray, its preimage and the slack together
   so subsequent row inequalities use the same witness. -/
@[expose] public section
noncomputable section
open C57a Metric Set
namespace Choi

variable {G : ℂ → ℂ} {c w : ℂ} {t : ℝ}

theorem FirstHit.image_lower (h : FirstHit G w t) (hg : InBlochClass G) :
    b₀ ≤ ‖t • w‖ := by
  by_contra! hsmall
  have hx := mem_ball_zero_iff.mp ((bonk_sheet hg).2 (mem_ball_zero_iff.mpr hsmall))
  rw [h.2.1] at hx
  exact a_small.not_ge hx.le

theorem contact_bounds (hg : InBlochClass G) (bad : blochRadius G < ENNReal.ofReal rho)
    (hc : ‖c‖ < infDist c (sheet G)ᶜ) (hw : w ∈ contact (sheet G)ᶜ c) :
    b₀ ≤ ‖w‖ ∧ ‖w‖ < 2 * rho := by
  have hlo : infDist 0 (sheet G)ᶜ ≤ dist 0 w := infDist_le_dist_of_mem hw.1
  rw [dist_zero_left] at hlo
  have hhi := dist_triangle (0 : ℂ) c w
  rw [dist_zero_left, dist_zero_left, ← hw.2] at hhi
  exact ⟨(origin_clear hg bad).trans hlo, by linarith [(sheet_obstacle hg bad).small c hc]⟩

def RayWitness (G : ℂ → ℂ) (w z : ℂ) (t : ℝ) : Prop :=
  (t = 1 ∧ a₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R1 ∧ deriv G z = 0) ∨
  (FirstHit G w t ∧ z = invSheet G (t • w) ∧ ‖z‖ = R1 ∧
    deriv G z ≠ 0 ∧ 0 ≤ dot w (z * deriv G z))

theorem contact_witness (hg : InBlochClass G) (bad : blochRadius G < ENNReal.ofReal rho)
    (hc : ‖c‖ < infDist c (sheet G)ᶜ) (hw : w ∈ contact (sheet G)ᶜ c) :
    ∃ (z : ℂ) (t : ℝ), RayWitness G w z t ∧ G z = t • w ∧ b₀ ≤ ‖G z‖ ∧
      0 ≤ ‖w‖ - ‖G z‖ ∧ ‖w‖ - ‖G z‖ < 2 * rho := by
  obtain ⟨hl, hu⟩ := contact_bounds hg bad hc hw
  rcases classify hg hc hw with ⟨z, ha, hr, hz, hd⟩ | ⟨t, z, ht, hi, hr, hz, hd, hdot⟩
  · refine ⟨z, 1, .inl ⟨rfl, ha, hr, hd⟩, by rw [one_smul, hz], ?_⟩
    rw [hz, sub_self]
    exact ⟨hl, le_rfl, by unfold rho; norm_num⟩
  · refine ⟨z, t, .inr ⟨ht, hi, hr, hd, hdot⟩, hz, ?_⟩
    rw [hz]
    refine ⟨ht.image_lower hg, sub_nonneg.mpr ?_, (sub_le_self _ (norm_nonneg _)).trans_lt hu⟩
    rw [norm_smul, Real.norm_of_nonneg ht.1.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.1.2.le

end Choi
