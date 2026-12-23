module

/- G. Du (2026), via P. Zeng's bloch-constant-458. CC BY-NC-SA 4.0.
   Adaptation for Choi: keep the neighbourhood of the closed disk and
   allow a sup-radius hypothesis instead of assuming endpoint attainment. -/

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

namespace C57a

open Complex Metric Set Filter Topology Real


def HasSchlichtDisk (F : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ (c : ℂ) (U : Set ℂ), IsOpen U ∧ U ⊆ Metric.ball 0 1 ∧ Set.InjOn F U ∧
    Metric.ball c R ⊆ F '' U

noncomputable def blochRadius (F : ℂ → ℂ) : ENNReal :=
  ⨆ (R : ℝ) (_ : HasSchlichtDisk F R), ENNReal.ofReal R

noncomputable def blochConst : ℝ :=
  (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (Metric.ball 0 1)) (_ : deriv F 0 = 1),
    blochRadius F).toReal


def InBlochClass (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (ball 0 1) ∧
  F 0 = 0 ∧
  deriv F 0 = 1 ∧
  ∀ z ∈ ball 0 1, (1 - ‖z‖ ^ 2) * ‖deriv F z‖ ≤ 1

noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ((k.factorial : ℂ)⁻¹) * iteratedDeriv k f 0

noncomputable def mobiusDisk (a w : ℂ) : ℂ :=
  (w + a) / (1 + starRingEnd ℂ a * w)

lemma mobiusDisk_denom_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + starRingEnd ℂ a * w ≠ 0 := by
  intro h
  have h1 : ‖starRingEnd ℂ a * w‖ = 1 := by
    have : starRingEnd ℂ a * w = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  have h2 : ‖a‖ * ‖w‖ < 1 := by
    calc ‖a‖ * ‖w‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
      _ < 1 := by linarith
  linarith

lemma one_sub_norm_sq_mobiusDisk {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - ‖mobiusDisk a w‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by
  have hd : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha hw
  have hd_pos : 0 < ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by positivity
  simp only [mobiusDisk, norm_div, div_pow]
  rw [one_sub_div hd_pos.ne']
  congr 1
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hsq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

lemma mobiusDisk_mapsTo_ball {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (mobiusDisk a) (ball 0 1) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw ⊢
  have h1 := one_sub_norm_sq_mobiusDisk ha hw.le
  have hnum : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg a, norm_nonneg w]
  have hden : 0 < ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by
    have := mobiusDisk_denom_ne_zero ha hw.le; positivity
  have hpos : 0 < 1 - ‖mobiusDisk a w‖ ^ 2 := h1 ▸ div_pos hnum hden
  nlinarith [norm_nonneg (mobiusDisk a w)]

lemma mobiusDisk_comp_neg {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    mobiusDisk (-a) (mobiusDisk a w) = w := by
  have hd1 : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha hw.le
  have h1a : (1 : ℂ) - starRingEnd ℂ a * a ≠ 0 := by
    intro h
    have : (1 : ℂ) = starRingEnd ℂ a * a := sub_eq_zero.mp h
    have hre := congrArg Complex.re this
    simp only [Complex.one_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
    have hsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg a]
  have hmw : ‖mobiusDisk a w‖ < 1 := by
    simpa [mem_ball_zero_iff] using mobiusDisk_mapsTo_ball ha (mem_ball_zero_iff.mpr hw)
  have hd2 : 1 + starRingEnd ℂ (-a) * mobiusDisk a w ≠ 0 :=
    mobiusDisk_denom_ne_zero (by simpa using ha) hmw.le
  simp only [mobiusDisk, map_neg, neg_mul] at hd2 ⊢
  rw [div_eq_iff hd2]
  have hnum : (w + a) / (1 + starRingEnd ℂ a * w) + -a =
      (w * (1 - starRingEnd ℂ a * a)) / (1 + starRingEnd ℂ a * w) := by
    rw [eq_div_iff hd1, add_mul, div_mul_cancel₀ _ hd1]; ring
  have hden : 1 + -(starRingEnd ℂ a * ((w + a) / (1 + starRingEnd ℂ a * w))) =
      (1 - starRingEnd ℂ a * a) / (1 + starRingEnd ℂ a * w) := by
    rw [eq_div_iff hd1, add_mul, one_mul, neg_mul, mul_assoc, div_mul_cancel₀ _ hd1]; ring
  rw [hnum, hden]; ring

lemma hasDerivAt_mobiusDisk {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    HasDerivAt (mobiusDisk a) ((1 - (‖a‖ ^ 2 : ℂ)) / (1 + starRingEnd ℂ a * w) ^ 2) w := by
  have hd : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha hw
  have hnum : HasDerivAt (fun z : ℂ => z + a) 1 w := (hasDerivAt_id w).add_const a
  have hden : HasDerivAt (fun z : ℂ => 1 + starRingEnd ℂ a * z) (starRingEnd ℂ a) w := by
    simpa using (hasDerivAt_id w).const_mul (starRingEnd ℂ a) |>.const_add (1 : ℂ)
  have hq : HasDerivAt (fun z : ℂ => (z + a) / (1 + starRingEnd ℂ a * z))
      ((1 * (1 + starRingEnd ℂ a * w) - (w + a) * starRingEnd ℂ a) /
        (1 + starRingEnd ℂ a * w) ^ 2) w :=
    hnum.fun_div hden hd
  have hnorm : (‖a‖ ^ 2 : ℂ) = a * starRingEnd ℂ a := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hval : (1 * (1 + starRingEnd ℂ a * w) - (w + a) * starRingEnd ℂ a) /
        (1 + starRingEnd ℂ a * w) ^ 2 =
      (1 - (‖a‖ ^ 2 : ℂ)) / (1 + starRingEnd ℂ a * w) ^ 2 := by
    rw [hnorm]; ring
  change HasDerivAt (fun z : ℂ => (z + a) / (1 + starRingEnd ℂ a * z)) _ w
  rwa [← hval]

lemma differentiableOn_mobiusDisk {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mobiusDisk a) (ball 0 1) := fun _w hw =>
  (hasDerivAt_mobiusDisk ha (mem_ball_zero_iff.mp hw).le).differentiableAt.differentiableWithinAt

lemma isOpen_mobiusDisk_image {a : ℂ} (ha : ‖a‖ < 1) {U : Set ℂ} (hU : IsOpen U)
    (hU_sub : U ⊆ ball 0 1) : IsOpen (mobiusDisk a '' U) := by
  have heq : mobiusDisk a '' U = ball 0 1 ∩ mobiusDisk (-a) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hU_sub hw)
      exact ⟨mobiusDisk_mapsTo_ball ha (hU_sub hw), by
        simpa [mem_preimage, mobiusDisk_comp_neg ha hw1] using hw⟩
    · rintro ⟨hz, hpre⟩
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine ⟨mobiusDisk (-a) z, hpre, ?_⟩
      have ha' : ‖-a‖ < 1 := by simpa using ha
      have := mobiusDisk_comp_neg ha' hz1
      simpa using this
  rw [heq]
  have hcont : ContinuousOn (mobiusDisk (-a)) (ball 0 1) :=
    (differentiableOn_mobiusDisk (by simpa using ha)).continuousOn
  exact hcont.isOpen_inter_preimage isOpen_ball hU

def ClosedClass (G : ℂ → ℂ) : Prop :=
  InBlochClass G ∧ AnalyticOnNhd ℂ G (closedBall (0 : ℂ) 1)

theorem landau_disk {R : ℝ} (hR : 0 < R)
    (hB : ∀ G : ℂ → ℂ, ClosedClass G → ∀ t : ℝ, t < R → HasSchlichtDisk G t)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : deriv F 0 = 1)
    {r : ℝ} (hr : r < R) : HasSchlichtDisk F r := by
  by_cases hr0 : r ≤ 0
  · refine ⟨0, ∅, isOpen_empty, empty_subset _, injOn_empty F, ?_⟩
    have : ball (0 : ℂ) r = ∅ := Metric.ball_eq_empty.mpr hr0
    rw [this]; exact empty_subset _
  push Not at hr0
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between (show r / R < 1 by rwa [div_lt_one hR])
  have hρ_pos : 0 < ρ := lt_trans (div_pos hr0 hR) hρ_gt
  set Fρ : ℂ → ℂ := fun z => F ((ρ : ℂ) * z) / (ρ : ℂ)
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have hFρ_diff : DifferentiableOn ℂ Fρ (ball 0 (1 / ρ)) := by
    intro z hz
    have hρz : (ρ : ℂ) * z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      calc ρ * ‖z‖ < ρ * (1 / ρ) := mul_lt_mul_of_pos_left hz hρ_pos
        _ = 1 := mul_one_div_cancel hρ_pos.ne'
    have h1 : DifferentiableAt ℂ F ((ρ : ℂ) * z) := hF.differentiableAt (isOpen_ball.mem_nhds hρz)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (ρ : ℂ) * w) z := differentiableAt_id.const_mul _
    exact ((h1.comp z h2).div_const (ρ : ℂ)).differentiableWithinAt
  have hFρ_deriv : ∀ z ∈ ball 0 (1 / ρ), deriv Fρ z = deriv F ((ρ : ℂ) * z) := by
    intro z hz
    have hρz : (ρ : ℂ) * z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      calc ρ * ‖z‖ < ρ * (1 / ρ) := mul_lt_mul_of_pos_left hz hρ_pos
        _ = 1 := mul_one_div_cancel hρ_pos.ne'
    have h1 : HasDerivAt F (deriv F ((ρ : ℂ) * z)) ((ρ : ℂ) * z) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds hρz)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (ρ : ℂ) * w) (ρ : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (ρ : ℂ)
    have h3 := (h1.comp z h2).div_const (ρ : ℂ)
    simpa [Fρ, mul_div_cancel_right₀ _ hρ_ne] using h3.deriv
  have hcl_sub : closedBall (0 : ℂ) 1 ⊆ ball 0 (1 / ρ) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hz ((one_lt_div hρ_pos).mpr hρ_lt)
  set m : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) * ‖deriv Fρ z‖
  have hm_cont : ContinuousOn m (closedBall 0 1) := by
    have hd_cont : ContinuousOn (deriv Fρ) (closedBall 0 1) :=
      ((hFρ_diff.deriv isOpen_ball).continuousOn).mono hcl_sub
    exact ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).mul hd_cont.norm)
  obtain ⟨a, ha_cl, ha_max⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.mpr zero_le_one) hm_cont
  have h0_mem : (0 : ℂ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hm0 : m 0 = 1 := by
    have h0_ball : (0 : ℂ) ∈ ball 0 (1 / ρ) := hcl_sub h0_mem
    simp [m, hFρ_deriv 0 h0_ball, hF0]
  have hM_ge : 1 ≤ m a := hm0 ▸ ha_max h0_mem
  have ha_norm_lt : ‖a‖ < 1 := by
    have hle : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha_cl
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; have : m a = 0 := by simp [m, heq]
      linarith
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hFρ'_ne : deriv Fρ a ≠ 0 := by
    intro h0; have : m a = 0 := by simp [m, h0]
    linarith
  set scale : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv Fρ a
  have hscale_ne : scale ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr h1a_pos.ne') hFρ'_ne
  have hscale_norm : ‖scale‖ = m a := by
    simp only [scale, m, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1a_pos.le]
  set G : ℂ → ℂ := fun w => (Fρ (mobiusDisk a w) - Fρ a) / scale
  have hG_deriv : ∀ w ∈ ball 0 1,
      HasDerivAt G (deriv Fρ (mobiusDisk a w) /
        (deriv Fρ a * (1 + starRingEnd ℂ a * w) ^ 2)) w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hτw : mobiusDisk a w ∈ ball 0 1 := mobiusDisk_mapsTo_ball ha_norm_lt hw
    have hF1 : HasDerivAt Fρ (deriv Fρ (mobiusDisk a w)) (mobiusDisk a w) :=
      (hFρ_diff.differentiableAt (isOpen_ball.mem_nhds (hcl_sub (ball_subset_closedBall hτw)))).hasDerivAt
    have hτ1 := hasDerivAt_mobiusDisk ha_norm_lt hw1.le
    have hcomp := ((hF1.comp w hτ1).sub_const (Fρ a)).div_const scale
    have hval : deriv Fρ (mobiusDisk a w) * ((1 - (‖a‖ ^ 2 : ℂ)) / (1 + starRingEnd ℂ a * w) ^ 2) / scale =
        deriv Fρ (mobiusDisk a w) / (deriv Fρ a * (1 + starRingEnd ℂ a * w) ^ 2) := by
      have h1a_c : (1 - (‖a‖ ^ 2 : ℂ)) ≠ 0 := by
        have := Complex.ofReal_ne_zero.mpr h1a_pos.ne'
        simpa using this
      simp only [scale, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
      field_simp [h1a_c, hFρ'_ne]
    simpa only [G, Function.comp_def, hval] using hcomp
  have hG_bloch : InBlochClass G := by
    refine ⟨fun w hw => (hG_deriv w hw).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
    · simp [G, mobiusDisk]
    · have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
      have := (hG_deriv 0 h0).deriv
      simp [mobiusDisk, hFρ'_ne] at this ⊢
      exact this
    · intro w hw
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      rw [(hG_deriv w hw).deriv]
      have hd_ne : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha_norm_lt hw1.le
      have h1 := one_sub_norm_sq_mobiusDisk ha_norm_lt hw1.le
      have hτ_cl : mobiusDisk a w ∈ closedBall 0 1 :=
        ball_subset_closedBall (mobiusDisk_mapsTo_ball ha_norm_lt hw)
      have hmax_w : m (mobiusDisk a w) ≤ m a := ha_max hτ_cl
      have hrel : (1 - ‖w‖ ^ 2) * ‖deriv Fρ (mobiusDisk a w) /
            (deriv Fρ a * (1 + starRingEnd ℂ a * w) ^ 2)‖ =
          m (mobiusDisk a w) / m a := by
        simp only [m, norm_div, norm_mul, norm_pow]
        rw [h1]
        have hd2 : ‖1 + starRingEnd ℂ a * w‖ ^ 2 ≠ 0 := by positivity
        have hF'_n : ‖deriv Fρ a‖ ≠ 0 := norm_ne_zero_iff.mpr hFρ'_ne
        field_simp [h1a_pos.ne', hd2, hF'_n]
      rw [hrel]
      exact (div_le_one (by linarith)).mpr hmax_w
  have hG_closed : ClosedClass G := by
    refine ⟨hG_bloch, ?_⟩
    intro w hw
    have hw1 := mem_closedBall_zero_iff.mp hw
    have hm : mobiusDisk a w ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff]
      have he := one_sub_norm_sq_mobiusDisk ha_norm_lt hw1
      have ha0 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have he' : 0 ≤ 1 - ‖mobiusDisk a w‖ ^ 2 := by rw [he]; positivity
      nlinarith
    have hmob : AnalyticAt ℂ (mobiusDisk a) w :=
      (analyticAt_id.add analyticAt_const).div
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
        (mobiusDisk_denom_ne_zero ha_norm_lt hw1)
    have hf := hFρ_diff.analyticOnNhd isOpen_ball _ (hcl_sub hm)
    exact ((hf.comp hmob).sub analyticAt_const).div_const
  have hrρ : r / ρ < R := by
    rw [div_lt_iff₀ hρ_pos, mul_comm]
    exact (div_lt_iff₀ hR).mp hρ_gt
  rcases hB G hG_closed (r / ρ) hrρ with ⟨c, U, hU_open, hU_sub, hG_inj, hball⟩
  set V : Set ℂ := (fun z : ℂ => (ρ : ℂ) * z) '' (mobiusDisk a '' U)
  have hV_open : IsOpen V := by
    have hU' : IsOpen (mobiusDisk a '' U) := isOpen_mobiusDisk_image ha_norm_lt hU_open hU_sub
    exact (Homeomorph.mulLeft₀ (ρ : ℂ) hρ_ne).isOpenMap _ hU'
  have hV_sub : V ⊆ ball 0 1 := by
    rintro _ ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hτw : ‖mobiusDisk a w‖ < 1 := mem_ball_zero_iff.mp (mobiusDisk_mapsTo_ball ha_norm_lt (hU_sub hw))
    nlinarith
  have hscale_ρ : (ρ : ℂ) * scale ≠ 0 := mul_ne_zero hρ_ne hscale_ne
  have hF_eq : ∀ w ∈ ball 0 1,
      F ((ρ : ℂ) * mobiusDisk a w) = ((ρ : ℂ) * scale) * G w + (ρ : ℂ) * Fρ a := by
    intro w _; simp only [G, Fρ]; field_simp [hρ_ne, hscale_ne]; ring
  have hV_inj : InjOn F V := by
    rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, rfl⟩ _ ⟨_, ⟨w₂, hw₂, rfl⟩, rfl⟩ hFeq
    rw [hF_eq w₁ (hU_sub hw₁), hF_eq w₂ (hU_sub hw₂)] at hFeq
    have hGw : G w₁ = G w₂ := mul_left_cancel₀ hscale_ρ (add_right_cancel hFeq)
    rw [hG_inj hw₁ hw₂ hGw]
  refine ⟨((ρ : ℂ) * scale) * c + (ρ : ℂ) * Fρ a, V, hV_open, hV_sub, hV_inj, ?_⟩
  intro y hy
  have hr_le : r ≤ ‖(ρ : ℂ) * scale‖ * (r / ρ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hscale_norm]
    rw [show ρ * m a * (r / ρ) = m a * r by field_simp]
    nlinarith
  set y' : ℂ := ((ρ : ℂ) * scale)⁻¹ * (y - (ρ : ℂ) * Fρ a)
  have hy' : y' ∈ ball c (r / ρ) := by
    rw [mem_ball_iff_norm] at hy ⊢
    have hdiff : y' - c = ((ρ : ℂ) * scale)⁻¹ * (y - (((ρ : ℂ) * scale) * c + (ρ : ℂ) * Fρ a)) := by
      simp only [y']; field_simp [hscale_ρ]; ring
    rw [hdiff, norm_mul, norm_inv]
    have hsn : 0 < ‖(ρ : ℂ) * scale‖ := norm_pos_iff.mpr hscale_ρ
    calc ‖(ρ : ℂ) * scale‖⁻¹ * ‖y - (((ρ : ℂ) * scale) * c + (ρ : ℂ) * Fρ a)‖
        < ‖(ρ : ℂ) * scale‖⁻¹ * r := by gcongr
      _ ≤ ‖(ρ : ℂ) * scale‖⁻¹ * (‖(ρ : ℂ) * scale‖ * (r / ρ)) := by gcongr
      _ = r / ρ := by field_simp [hsn.ne']
  rcases hball hy' with ⟨w, hw, hGw⟩
  refine ⟨(ρ : ℂ) * mobiusDisk a w, ⟨mobiusDisk a w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
  rw [hF_eq w (hU_sub hw), hGw]
  simp only [y']; field_simp [hscale_ρ]; ring

theorem blochConst_ge_of_forall_hasSchlichtDisk {R : ℝ} (hR : 0 ≤ R)
    (hAll : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → deriv F 0 = 1 →
      ∀ r : ℝ, r < R → HasSchlichtDisk F r) :
    R ≤ blochConst := by
  have hid_radius : blochRadius id ≤ 1 := by
    unfold blochRadius
    refine iSup₂_le fun r hr => ?_
    rcases hr with ⟨c, U, _, hU_sub, _, hball⟩
    have hr1 : r ≤ 1 := by
      by_contra hlt
      push Not at hlt
      let δ : ℝ := (r + 1) / 2
      have hδ_def : δ = (r + 1) / 2 := rfl
      have hδ_gt : 1 < δ := by linarith
      have hδ_lt : δ < r := by linarith
      have hδ_pos : 0 ≤ δ := by linarith
      have hp1 : c + (δ : ℂ) ∈ ball c r := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos]
        exact hδ_lt
      have hp2 : c - (δ : ℂ) ∈ ball c r := by
        rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos]
        exact hδ_lt
      have hm1 : c + (δ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rcases hball hp1 with ⟨w, hw, rfl⟩; exact hU_sub hw
      have hm2 : c - (δ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rcases hball hp2 with ⟨w, hw, rfl⟩; exact hU_sub hw
      rw [mem_ball_zero_iff] at hm1 hm2
      have h2δ : ‖(2 * δ : ℂ)‖ ≤ ‖c + (δ : ℂ)‖ + ‖c - (δ : ℂ)‖ := by
        have : (2 * δ : ℂ) = (c + (δ : ℂ)) - (c - (δ : ℂ)) := by ring
        rw [this]; exact norm_sub_le _ _
      have h2δ' : ‖(2 * δ : ℂ)‖ = 2 * δ := by
        rw [show (2 * δ : ℂ) = ((2 * δ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    exact ENNReal.ofReal_le_one.mpr hr1
  have hinf_ne_top :
      (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : deriv F 0 = 1),
        blochRadius F) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : deriv F 0 = 1), blochRadius F)
        ≤ ⨅ (_ : DifferentiableOn ℂ id (ball 0 1)) (_ : deriv id 0 = 1), blochRadius id :=
          iInf_le _ id
      _ ≤ ⨅ (_ : deriv id 0 = 1), blochRadius id := iInf_le _ differentiableOn_id
      _ ≤ blochRadius id := iInf_le _ (by simp)
      _ ≤ 1 := hid_radius
  have hinf_ge : ENNReal.ofReal R ≤
      ⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : deriv F 0 = 1), blochRadius F := by
    refine le_iInf fun F => le_iInf fun hF => le_iInf fun hF0 => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases hR0 : R = 0
    · simp [hR0]
    have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    set δ : ℝ := min (R / 2) (ε.toReal / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hRpos) (half_pos (ENNReal.toReal_pos hε.ne' hε_top))
    have hsch : HasSchlichtDisk F (R - δ) := hAll F hF hF0 (R - δ) (by linarith)
    have hle_rad : ENNReal.ofReal (R - δ) ≤ blochRadius F :=
      le_iSup₂_of_le (R - δ) hsch le_rfl
    have hδ_le_ε : ENNReal.ofReal δ ≤ ε := by
      calc ENNReal.ofReal δ ≤ ENNReal.ofReal ε.toReal :=
            ENNReal.ofReal_le_ofReal (le_trans (min_le_right _ _)
              (by linarith [ENNReal.toReal_nonneg (a := ε)]))
        _ = ε := ENNReal.ofReal_toReal hε_top
    calc ENNReal.ofReal R = ENNReal.ofReal ((R - δ) + δ) := by rw [sub_add_cancel]
      _ = ENNReal.ofReal (R - δ) + ENNReal.ofReal δ :=
          ENNReal.ofReal_add (by linarith [min_le_left (R / 2) (ε.toReal / 2)]) hδ_pos.le
      _ ≤ blochRadius F + ε := add_le_add hle_rad hδ_le_ε
  unfold blochConst
  calc R = (ENNReal.ofReal R).toReal := (ENNReal.toReal_ofReal hR).symm
    _ ≤ _ := ENNReal.toReal_mono hinf_ne_top hinf_ge


lemma deriv_differentiableOn {F : ℂ → ℂ} (hF : InBlochClass F) :
    DifferentiableOn ℂ (deriv F) (ball 0 1) :=
  hF.1.deriv isOpen_ball

lemma iteratedDeriv_differentiableOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) (ball 0 1) := by
  induction n with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball

lemma bloch_taylor_sum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : z ∈ ball 0 1) :
    HasSum (fun k : ℕ => taylorCoeff f k * z ^ k) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  convert h using 1
  ext k
  simp only [taylorCoeff, sub_zero, smul_eq_mul]
  ring

lemma bloch_coeff_zero {F : ℂ → ℂ} (hF : InBlochClass F) :
    taylorCoeff (deriv F) 0 = 1 := by
  simp [taylorCoeff, hF.2.2.1]

lemma bloch_deriv_deriv_zero {F : ℂ → ℂ} (hF : InBlochClass F) :
    deriv (deriv F) 0 = 0 := by
  set f := deriv F
  have hf : DifferentiableOn ℂ f (ball 0 1) := deriv_differentiableOn hF
  have hf0 : f 0 = 1 := hF.2.2.1
  have hbound : ∀ z ∈ ball 0 1, (1 - ‖z‖ ^ 2) * ‖f z‖ ≤ 1 := hF.2.2.2
  by_contra hne
  set u : ℂ := starRingEnd ℂ (deriv f 0) / (‖deriv f 0‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_ne_zero_iff.mpr hne]
  have hprod : deriv f 0 * u = (‖deriv f 0‖ : ℂ) := by
    simp only [u]
    have h1 : deriv f 0 * starRingEnd ℂ (deriv f 0) = (‖deriv f 0‖ ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hne_r : (‖deriv f 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
    calc deriv f 0 * (starRingEnd ℂ (deriv f 0) / (‖deriv f 0‖ : ℂ))
        = (deriv f 0 * starRingEnd ℂ (deriv f 0)) / (‖deriv f 0‖ : ℂ) := by ring
      _ = (‖deriv f 0‖ ^ 2 : ℂ) / (‖deriv f 0‖ : ℂ) := by rw [h1]
      _ = (‖deriv f 0‖ : ℂ) := by field_simp [hne_r]
  set g : ℂ → ℂ := fun w => f (w * u)
  have hg_deriv : HasDerivAt g (deriv f 0 * u) 0 := by
    have hfd : HasDerivAt f (deriv f 0) (0 * u) := by
      simpa using (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hwu : HasDerivAt (fun w : ℂ => w * u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const u
    simpa [g, Function.comp_def] using hfd.comp (0 : ℂ) hwu
  have hre_deriv : HasDerivAt (fun t : ℝ => (g (t : ℂ)).re) ‖deriv f 0‖ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv f 0 * u) 0 := hg_deriv.comp_ofReal
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [Function.comp_def, hprod] using h2
  set φ : ℝ → ℝ := fun t => (1 - t ^ 2) * (g (t : ℂ)).re
  have hφ_deriv : HasDerivAt φ ‖deriv f 0‖ 0 := by
    have hpoly : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
      simpa using hsq.const_sub (1 : ℝ)
    have hmul := hpoly.fun_mul hre_deriv
    simpa [φ, g, hf0] using hmul
  have hφ_le : ∀ t ∈ Ioo (-1 : ℝ) 1, φ t ≤ φ 0 := by
    intro t ht
    have htz : (t : ℂ) * u ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_eq_abs]
      exact abs_lt.mpr ht
    have h1 : (1 - t ^ 2) * ‖f ((t : ℂ) * u)‖ ≤ 1 := by
      have hb := hbound ((t : ℂ) * u) htz
      have hnt : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 := by
        rw [norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
      rwa [hnt] at hb
    have h2 : (1 - t ^ 2) * (f ((t : ℂ) * u)).re ≤ (1 - t ^ 2) * ‖f ((t : ℂ) * u)‖ := by
      apply mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      nlinarith [ht.1, ht.2]
    simpa [φ, g, hf0] using le_trans h2 h1
  have hloc : IsLocalMax φ 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hφ_le t ht
  have hzero : ‖deriv f 0‖ = 0 := hloc.hasDerivAt_eq_zero hφ_deriv
  exact hne (norm_eq_zero.mp hzero)

lemma bloch_coeff_one {F : ℂ → ℂ} (hF : InBlochClass F) :
    taylorCoeff (deriv F) 1 = 0 := by
  simp [taylorCoeff, bloch_deriv_deriv_zero hF]

lemma bloch_coeff_two_norm_le_one {F : ℂ → ℂ} (hF : InBlochClass F) :
    ‖taylorCoeff (deriv F) 2‖ ≤ 1 := by
  set f := deriv F
  have hf : DifferentiableOn ℂ f (ball 0 1) := deriv_differentiableOn hF
  have hf0 : f 0 = 1 := hF.2.2.1
  have hf'0 : deriv f 0 = 0 := bloch_deriv_deriv_zero hF
  set q1 : ℂ → ℂ := dslope f 0
  have hq1_diff : DifferentiableOn ℂ q1 (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf
  have hq1_0 : q1 0 = 0 := by simp [q1, dslope_same, hf'0]
  set q2 : ℂ → ℂ := dslope q1 0
  have hq2_diff : DifferentiableOn ℂ q2 (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hq1_diff
  have hf_eq : ∀ z : ℂ, f z = 1 + z ^ 2 * q2 z := by
    intro z
    have h1 : z * q1 z = f z - f 0 := by simpa [q1, smul_eq_mul] using sub_smul_dslope f 0 z
    have h2 : z * q2 z = q1 z - q1 0 := by simpa [q2, smul_eq_mul] using sub_smul_dslope q1 0 z
    rw [hf0] at h1; rw [hq1_0, sub_zero] at h2
    calc f z = 1 + z * q1 z := by linear_combination -h1
      _ = 1 + z * (z * q2 z) := by rw [h2]
      _ = 1 + z ^ 2 * q2 z := by ring
  have hq2_zero : q2 0 = taylorCoeff f 2 := by
    have hderiv_f : ∀ z ∈ ball 0 1, deriv f z = 2 * z * q2 z + z ^ 2 * deriv q2 z := by
      intro z hz
      have hq2a := (hq2_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
        simpa [pow_one] using (hasDerivAt_id z).fun_pow 2
      have hf' : HasDerivAt (fun w : ℂ => 1 + w ^ 2 * q2 w) (2 * z * q2 z + z ^ 2 * deriv q2 z) z := by
        simpa using (hsq.fun_mul hq2a).const_add (1 : ℂ)
      have heq_f : f = fun w => 1 + w ^ 2 * q2 w := funext hf_eq
      rw [heq_f]; exact hf'.deriv
    have hderiv_ev : deriv f =ᶠ[𝓝 0] (fun z => 2 * z * q2 z + z ^ 2 * deriv q2 z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact hderiv_f z hz
    have hq2d' : DifferentiableAt ℂ (deriv q2) 0 :=
      (hq2_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hq2a0 := (hq2_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hterm1 : HasDerivAt (fun z : ℂ => 2 * z * q2 z) (2 * q2 0) 0 := by
      have h2z : HasDerivAt (fun z : ℂ => 2 * z) 2 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
      simpa using h2z.fun_mul hq2a0
    have hterm2 : HasDerivAt (fun z : ℂ => z ^ 2 * deriv q2 z) 0 0 := by
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).fun_pow 2
      simpa using hsq.fun_mul hq2d'.hasDerivAt
    have hdd : deriv (deriv f) 0 = 2 * q2 0 := by
      rw [hderiv_ev.deriv_eq]
      simpa using (hterm1.fun_add hterm2).deriv
    rw [taylorCoeff, iteratedDeriv_succ, iteratedDeriv_one, hdd]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    ring
  rw [← hq2_zero]
  by_cases hq0 : q2 0 = 0
  · simp [hq0]
  set θ : ℝ := -(Complex.arg (q2 0)) / 2
  set u : ℂ := Complex.exp ((θ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_sq : u ^ 2 * q2 0 = (‖q2 0‖ : ℂ) := by
    have h1 : u ^ 2 = Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) := by
      simp only [u, ← Complex.exp_nat_mul]
      congr 1; simp only [θ]; push_cast; ring
    rw [h1]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (q2 0)
    calc Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) * q2 0
        = Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) *
            ((‖q2 0‖ : ℂ) * Complex.exp ((Complex.arg (q2 0) : ℂ) * I)) := by rw [hpolar]
      _ = (‖q2 0‖ : ℂ) * (Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) *
            Complex.exp ((Complex.arg (q2 0) : ℂ) * I)) := by ring
      _ = (‖q2 0‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; simp
      _ = (‖q2 0‖ : ℂ) := by simp
  have hle_t : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t ^ 2) * (u ^ 2 * q2 ((t : ℂ) * u)).re ≤ 1 := by
    intro t ht
    have htz : (t : ℂ) * u ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hu_norm, mul_one,
        Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have hnt : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 := by
      rw [norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_of_nonneg ht.1.le]
    have hb : (1 - t ^ 2) * (f ((t : ℂ) * u)).re ≤ 1 := by
      have h1 := hF.2.2.2 ((t : ℂ) * u) htz
      rw [hnt] at h1
      exact le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by nlinarith [ht.1, ht.2])) h1
    have hre : (f ((t : ℂ) * u)).re = 1 + t ^ 2 * (u ^ 2 * q2 ((t : ℂ) * u)).re := by
      rw [hf_eq ((t : ℂ) * u)]
      have : ((t : ℂ) * u) ^ 2 * q2 ((t : ℂ) * u) = ((t ^ 2 : ℝ) : ℂ) * (u ^ 2 * q2 ((t : ℂ) * u)) := by
        push_cast; ring
      rw [this, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
    rw [hre] at hb
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht.1
    nlinarith
  have htend : Tendsto (fun t : ℝ => (1 - t ^ 2) * (u ^ 2 * q2 ((t : ℂ) * u)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - 0 ^ 2) * (u ^ 2 * q2 (((0 : ℝ) : ℂ) * u)).re)) := by
    have hq2c : ContinuousAt q2 (((0 : ℝ) : ℂ) * u) := by
      simpa using (hq2_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
    have htu : ContinuousAt (fun t : ℝ => (t : ℂ) * u) 0 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    have hc1 : ContinuousAt (fun t : ℝ => (u ^ 2 * q2 ((t : ℂ) * u)).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul (ContinuousAt.comp (g := q2) (f := fun t : ℝ => (t : ℂ) * u) hq2c htu))
    have hc2 : ContinuousAt (fun t : ℝ => (1 - t ^ 2) * (u ^ 2 * q2 ((t : ℂ) * u)).re) 0 :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).mul hc1
    exact hc2.continuousWithinAt
  have hlim_le : (1 - (0 : ℝ) ^ 2) * (u ^ 2 * q2 (((0 : ℝ) : ℂ) * u)).re ≤ 1 :=
    le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hle_t t ht)
  simpa [hu_sq] using hlim_le

lemma bloch_coeff_cauchy_sq {F : ℂ → ℂ} (hF : InBlochClass F) {k : ℕ} (hk : 1 ≤ k) :
    ‖taylorCoeff (deriv F) k‖ ^ 2 * (4 * (k : ℝ) ^ k) ≤ ((k + 2 : ℝ) ^ (k + 2)) := by
  set f := deriv F
  have hf : DifferentiableOn ℂ f (ball 0 1) := deriv_differentiableOn hF
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  set R : ℝ := Real.sqrt ((k : ℝ) / ((k : ℝ) + 2))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hk_pos hk2_pos)
  have hR_sq : R ^ 2 = (k : ℝ) / ((k : ℝ) + 2) := Real.sq_sqrt (div_nonneg hk_pos.le hk2_pos.le)
  have hR_lt1 : R < 1 := by
    have hlt : (k : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one hk2_pos).mpr (by linarith)
    nlinarith [hR_sq, hR_pos]
  have hcl_sub : closedBall (0 : ℂ) R ⊆ ball 0 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz hR_lt1
  have hdiff : DiffContOnCl ℂ f (ball 0 R) := by
    refine ⟨hf.mono (ball_subset_ball hR_lt1.le), ?_⟩
    rw [closure_ball (0 : ℂ) hR_pos.ne']
    exact hf.continuousOn.mono hcl_sub
  have hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ ((k : ℝ) + 2) / 2 := by
    intro z hz
    have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hb := hF.2.2.2 z (hcl_sub (sphere_subset_closedBall hz))
    rw [hzn, hR_sq] at hb
    have h1m : 1 - (k : ℝ) / ((k : ℝ) + 2) = 2 / ((k : ℝ) + 2) := by
      field_simp [hk2_pos.ne']; ring
    rw [h1m] at hb
    calc ‖f z‖ = ((k : ℝ) + 2) / 2 * (2 / ((k : ℝ) + 2) * ‖f z‖) := by
          field_simp [hk2_pos.ne']
      _ ≤ ((k : ℝ) + 2) / 2 * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ((k : ℝ) + 2) / 2 := mul_one _
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hdiff hC
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have ha_le : ‖taylorCoeff f k‖ ≤ (((k : ℝ) + 2) / 2) / R ^ k := by
    rw [taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖ ≤
        (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * (((k : ℝ) + 2) / 2) / R ^ k) :=
      mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfact_pos.le)
    convert h1 using 1
    field_simp [hfact_pos.ne']
  have ha_sq : ‖taylorCoeff f k‖ ^ 2 ≤ ((((k : ℝ) + 2) / 2) / R ^ k) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ha_le 2
  have hRk2 : (R ^ k) ^ 2 = ((k : ℝ) / ((k : ℝ) + 2)) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, hR_sq]
  rw [div_pow, hRk2, div_pow, div_pow] at ha_sq
  have hkk_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
  have hk2k_pos : (0 : ℝ) < ((k : ℝ) + 2) ^ k := pow_pos hk2_pos k
  have h4kk_pos : (0 : ℝ) < 4 * (k : ℝ) ^ k := by positivity
  have hrhs_eq : (((k : ℝ) + 2) ^ 2 / 2 ^ 2) / ((k : ℝ) ^ k / ((k : ℝ) + 2) ^ k) =
      ((k : ℝ) + 2) ^ (k + 2) / (4 * (k : ℝ) ^ k) := by
    rw [pow_add]
    field_simp [hkk_pos.ne', hk2k_pos.ne']
    ring
  rw [hrhs_eq] at ha_sq
  have hmul := (le_div_iff₀ h4kk_pos).mp ha_sq
  simpa [Nat.cast_add, Nat.cast_ofNat] using hmul

lemma bloch_coeff_exp_bound {F : ℂ → ℂ} (hF : InBlochClass F) {k : ℕ} (hk : 1 ≤ k) :
    ‖taylorCoeff (deriv F) k‖ ≤ (Real.exp 1 / 2) * ((k : ℝ) + 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsq := bloch_coeff_cauchy_sq hF hk
  have hexp_k : ((k : ℝ) + 2) ^ k ≤ (Real.exp 1) ^ 2 * (k : ℝ) ^ k := by
    have h1 : 1 + 2 / (k : ℝ) ≤ Real.exp (2 / (k : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (2 / (k : ℝ))
    have h2 : (1 + 2 / (k : ℝ)) ^ k ≤ (Real.exp (2 / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) h1 k
    have h3 : (Real.exp (2 / (k : ℝ))) ^ k = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; field_simp [hk_pos.ne']
    have h4 : (1 + 2 / (k : ℝ)) ^ k = ((k : ℝ) + 2) ^ k / (k : ℝ) ^ k := by
      rw [← div_pow]; congr 1; field_simp [hk_pos.ne']
    rw [h4, h3] at h2
    exact (div_le_iff₀ (pow_pos hk_pos k)).mp h2
  have hkk_pos : (0 : ℝ) < 4 * (k : ℝ) ^ k := by positivity
  have hsq2 : ‖taylorCoeff (deriv F) k‖ ^ 2 ≤ ((Real.exp 1 / 2) * ((k : ℝ) + 2)) ^ 2 := by
    have hnum : ((k : ℝ) + 2) ^ (k + 2) ≤ ((Real.exp 1 / 2) * ((k : ℝ) + 2)) ^ 2 * (4 * (k : ℝ) ^ k) := by
      rw [pow_add]
      calc ((k : ℝ) + 2) ^ k * ((k : ℝ) + 2) ^ 2
          ≤ ((Real.exp 1) ^ 2 * (k : ℝ) ^ k) * ((k : ℝ) + 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hexp_k (by positivity)
        _ = ((Real.exp 1 / 2) * ((k : ℝ) + 2)) ^ 2 * (4 * (k : ℝ) ^ k) := by ring
    exact le_of_mul_le_mul_right (le_trans hsq hnum) hkk_pos
  have hrhs_nn : 0 ≤ (Real.exp 1 / 2) * ((k : ℝ) + 2) := by positivity
  nlinarith [norm_nonneg (taylorCoeff (deriv F) k), hrhs_nn]

lemma bloch_prim_taylor_sum {F : ℂ → ℂ} (hF : InBlochClass F) {z : ℂ} (hz : z ∈ ball 0 1) :
    HasSum (fun k : ℕ => taylorCoeff (deriv F) k * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) (F z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hF.1 hz
  have h0 : ((0 : ℕ).factorial : ℂ)⁻¹ • z ^ 0 • iteratedDeriv 0 F 0 = 0 := by
    simp [hF.2.1]
  have hshift := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, sub_zero, h0] at hshift
  convert hshift using 1
  ext k
  have hit : iteratedDeriv (k + 1) F 0 = iteratedDeriv k (deriv F) 0 := by
    rw [iteratedDeriv_succ']
  simp only [taylorCoeff, smul_eq_mul, hit, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hkf]

end C57a
