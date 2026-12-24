module

public import Choi.CloseZeros

/- Section 8, Lemma 8.5: the remaining three-variable box domain.
   The exclusion on this domain is not assumed anywhere unconditionally. -/
@[expose] public section
noncomputable section
open C57a Real Metric Set
open scoped ComplexConjugate
namespace Choi

def AAExclusion : Prop := ∀ (H : ℂ → ℂ), InBlochClass H → ∀ s t θ : ℝ,
  a₀ ≤ s → s ≤ t → t ≤ R1 → θ ∈ Icc delta₀ (ticks 29130) → deriv H s = 0 →
    deriv H ((t : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0

private lemma positive_angle (hx : AAExclusion) {H : ℂ → ℂ} (hg : InBlochClass H)
    {s : ℝ} {w : ℂ} (hs : a₀ ≤ s) (ht : s ≤ ‖w‖) (hu : ‖w‖ ≤ R1)
    (ha : delta₀ ≤ |w.arg|) (hb : |w.arg| ≤ ticks 29130) (hd : deriv H s = 0)
    (hw : deriv H w = 0) : False := by
  rcases le_or_gt 0 w.arg with hp | hp
  · rw [abs_of_nonneg hp] at ha hb
    apply hx H hg s ‖w‖ w.arg hs ht hu ⟨ha,hb⟩ hd
    rwa [Complex.norm_mul_exp_arg_mul_I]
  · have he : (conj w).arg = |w.arg| := by
      rw [Complex.arg_conj, ite_eq_right (by linarith [pi_pos]), abs_of_neg hp]
    apply hx _ (reflect_bloch hg) s ‖w‖ |w.arg| hs ht hu ⟨ha,hb⟩ (by simp [hd])
    have he' : (‖w‖ : ℂ) * Complex.exp ((|w.arg| : ℝ) * Complex.I) = conj w := by
      simpa only [he, Complex.norm_conj] using Complex.norm_mul_exp_arg_mul_I (conj w)
    simp [he',hw]

private theorem ordered_aa (hx : AAExclusion) {G : ℂ → ℂ} (hg : InBlochClass G)
    {z u : ℂ} (hne : z ≠ u) (hz : ‖z‖ ≤ ‖u‖) (hu : ‖u‖ ≤ R1)
    (hd : deriv G z = 0) (he : deriv G u = 0) : ticks 29130 < separation z.arg u.arg := by
  by_contra! hb
  have ha := close_zeros hg hne (hz.trans hu) hu hd he
  have hs := critical_min hg hd
  have hp := a_pos.trans_le hs
  have hn := norm_pos_iff.mp hp
  have hr := Complex.ofReal_ne_zero.mpr hp.ne'
  let a := z / (‖z‖ : ℂ)
  have hne' : a ≠ 0 := div_ne_zero hn hr
  have hnorm : ‖a‖ = 1 := by
    rw [show a = _ from rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le,div_self hp.ne']
  let w := u / a
  have hw : ‖w‖ = ‖u‖ := by rw [show w = u / a from rfl,norm_div,hnorm,div_one]
  have heq : separation z.arg u.arg = |w.arg| := by
    rw [separation_comm, separation_arg (norm_pos_iff.mp (hp.trans_le hz)) hn]
    have he' : w = (u / z) * (‖z‖ : ℂ) := by unfold w a; field_simp
    rw [he', Complex.arg_mul_real hp]
  rw [heq] at ha hb
  apply positive_angle hx (rescale_bloch hg hne' hnorm.le) hs (hz.trans hw.ge) (hw.le.trans hu) ha.le hb
  · have hi : (‖z‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hp.le]
      exact (hz.trans hu).trans_lt (by norm_num [R1])
    rw [(rescale_hasDerivAt hg hne' hnorm.le hi).deriv, show a * (‖z‖ : ℂ) = z from div_mul_cancel₀ _ hr, hd]
  · have hi : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ((hw.le.trans hu).trans_lt (by norm_num [R1]))
    rw [(rescale_hasDerivAt hg hne' hnorm.le hi).deriv, show a * w = u from mul_div_cancel₀ _ hne', he]

theorem typeASeparation_of_boxes (hx : AAExclusion) {G : ℂ → ℂ} (hg : InBlochClass G) :
    TypeASeparation G := by
  intro z u hne hz hu hd he
  have h : deltaA < ticks 29130 := by unfold deltaA ticks; linarith [pi_pos]
  apply h.trans
  rcases le_total ‖z‖ ‖u‖ with hl | hl
  · exact ordered_aa hx hg hne hl hu hd he
  rw [separation_comm]
  exact ordered_aa hx hg hne.symm hl hz he hd

theorem cases_of_aa_boxes (hx : AAExclusion) {G : ℂ → ℂ} (hg : ClosedClass G)
    (bad : blochRadius G < ENNReal.ofReal rho) :
    ∃ c, ExtremeCenter (sheet G)ᶜ c ∧ (CaseI G c ∨ CaseII G c) :=
  cases_of_separation hg bad (typeASeparation_of_boxes hx hg.1)

end Choi
