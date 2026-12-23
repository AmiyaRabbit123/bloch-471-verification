module

public import Choi.Singular
public import Choi.Bonk

/- Section 5. Parameters are fractions of the whole ray; the cone inequality
   uses a dot product to avoid any convention for the argument of a complex number. -/
@[expose] public section
noncomputable section
open C57a Set Complex Metric Filter Topology
namespace Choi

variable {G : ℂ → ℂ} {w c : ℂ} {r t : ℝ}

def FirstHit (G : ℂ → ℂ) (w : ℂ) (t : ℝ) : Prop :=
  t ∈ Ioo (0 : ℝ) 1 ∧ ‖invSheet G (t • w)‖ = R1 ∧
  ∀ s ∈ Ico (0 : ℝ) t, ‖invSheet G (s • w)‖ < R1

theorem first_hit (hg : InBlochClass G) (hc : ‖c‖ < r) (hw : dist c w = r)
    (hs : ball c r ⊆ sheet G) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (ha' : R1 ≤ ‖invSheet G (a • w)‖) : ∃ t, FirstHit G w t := by
  have p := maximal_patch hg
  let f : ℝ → ℝ := fun s => ‖invSheet G (s • w)‖
  have h0 : f 0 < R1 := by simp [f, p.fixed, R1]
  have hf : ContinuousOn f (Icc 0 a) := by
    intro s hsa
    have h := hs (radial_inside hc hw hsa.1 (hsa.2.trans_lt ha.2))
    have hu : ContinuousAt (fun u : ℝ => u • w) s := by fun_prop
    exact (((p.analytic _ h).continuousAt.comp (f := fun u : ℝ => u • w) hu).norm).continuousWithinAt
  let K := {s ∈ Icc 0 a | R1 ≤ f s}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hf) (fun _ h => h.1)
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := hK.exists_isLeast ⟨a, right_mem_Icc.mpr ha.1,ha'⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by intro h; rw [← h] at ht'; exact h0.not_ge ht')
  have hu : Icc 0 t ⊆ Icc 0 a := Icc_subset_Icc_right ht.2
  obtain ⟨s,hst,he⟩ := intermediate_value_Icc ht.1 (hf.mono hu) (show R1 ∈ Icc (f 0) (f t) from ⟨h0.le,ht'⟩)
  have hts := hm (show s ∈ K from ⟨hu hst,he.ge⟩)
  have hst' := le_antisymm hst.2 hts
  subst s
  exact ⟨t, ⟨ht0,ht.2.trans_lt ha.2⟩, he, fun u h => lt_of_not_ge fun hge =>
    h.2.not_ge (hm (show u ∈ K from ⟨hu ⟨h.1,h.2.le⟩,hge⟩))⟩

lemma slope_left {f : ℝ → ℝ} {d : ℝ} (ht : 0 < t) (hd : HasDerivAt f d t)
    (hm : ∀ s ∈ Ico 0 t, f s ≤ f t) : 0 ≤ d := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht)] with s hs
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.2.le)
    (sub_nonpos.mpr (hm _ ⟨by linarith [hs.1], by linarith [hs.2]⟩))

lemma inverse_deriv (hg : InBlochClass G) {x : ℂ} (hx : x ∈ sheet G) :
    deriv G (invSheet G x) * deriv (invSheet G) x = 1 := by
  have p := maximal_patch hg
  have hf := (hg.1.analyticOnNhd isOpen_ball _ (p.inside hx)).differentiableAt.hasDerivAt
  have hd := hf.comp x (p.analytic x hx).differentiableAt.hasDerivAt
  have he : G ∘ invSheet G =ᶠ[𝓝 x] id := eventually_of_mem (p.opened.mem_nhds hx) fun y hy => p.right y hy
  exact hd.unique ((hasDerivAt_id x).congr_of_eventuallyEq he)

theorem cone (hg : InBlochClass G) (ht : FirstHit G w t) (hx : t • w ∈ sheet G) :
    0 ≤ dot w (invSheet G (t • w) * deriv G (invSheet G (t • w))) := by
  let z := invSheet G (t • w)
  let d := deriv (invSheet G) (t • w) * w
  let F : ℂ → ℂ := fun v => invSheet G (v*w) * starRingEnd ℂ z
  have h1 : HasDerivAt F (d * starRingEnd ℂ z) (t : ℂ) := by
    have hd := ((maximal_patch hg).analytic _ hx).differentiableAt.hasDerivAt
    have he : HasDerivAt (fun v : ℂ => v*w) w (t : ℂ) := by simpa using (hasDerivAt_id (t : ℂ)).mul_const w
    exact (hd.comp (t : ℂ) he).mul_const _
  have h2 : 0 ≤ (d * starRingEnd ℂ z).re := by
    apply slope_left ht.1.1 h1.real_of_complex
    intro s hs
    change (invSheet G (s • w) * starRingEnd ℂ z).re ≤ (z * starRingEnd ℂ z).re
    calc
      _ ≤ ‖invSheet G (s • w) * starRingEnd ℂ z‖ := Complex.re_le_norm _
      _ ≤ ‖z‖ * ‖z‖ := by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right ((ht.2.2 s hs).le.trans ht.2.1.ge) (norm_nonneg _)
      _ = _ := by rw [← sq, Complex.sq_norm]; simp [Complex.normSq_apply]
  have he : deriv G z * d = w := by
    unfold d z; rw [← mul_assoc, inverse_deriv hg hx, one_mul]
  change 0 ≤ dot w (z * deriv G z)
  have hid : dot w (z * deriv G z) = (d * starRingEnd ℂ z).re * ‖deriv G z‖ ^ 2 := by
    conv_lhs => lhs; rw [← he]
    simp only [dot, mul_re, mul_im, conj_re, conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hid]
  exact mul_nonneg h2 (sq_nonneg _)

def caseA (G : ℂ → ℂ) (w : ℂ) := ∃ z : ℂ,
  1 / Real.sqrt 3 ≤ ‖z‖ ∧ ‖z‖ ≤ R1 ∧ G z = w ∧ deriv G z = 0

def caseB (G : ℂ → ℂ) (w : ℂ) := ∃ (t : ℝ) (z : ℂ),
  FirstHit G w t ∧ z = invSheet G (t • w) ∧ ‖z‖ = R1 ∧ G z = t • w ∧
  deriv G z ≠ 0 ∧ 0 ≤ dot w (z * deriv G z)

theorem caseB_of_reaches (hg : InBlochClass G) (hc : ‖c‖ < infDist c (sheet G)ᶜ)
    (hw : w ∈ contact (sheet G)ᶜ c) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (ha' : R1 ≤ ‖invSheet G (a • w)‖) : caseB G w := by
  have hs : ball c (infDist c (sheet G)ᶜ) ⊆ sheet G := ball_infDist_compl_subset
  obtain ⟨t,ht⟩ := first_hit hg hc hw.2.symm hs ha ha'
  have hx := hs (radial_inside hc hw.2.symm ht.1.1.le ht.1.2)
  refine ⟨t,_,ht,rfl,ht.2.1,(maximal_patch hg).right _ hx,?_,cone hg ht hx⟩
  intro hd
  have he := inverse_deriv hg hx
  rw [hd, zero_mul] at he
  exact zero_ne_one he

theorem classify (hg : InBlochClass G) (hc : ‖c‖ < infDist c (sheet G)ᶜ)
    (hw : w ∈ contact (sheet G)ᶜ c) : caseA G w ∨ caseB G w := by
  have hs : ball c (infDist c (sheet G)ᶜ) ⊆ sheet G := ball_infDist_compl_subset
  by_cases h : ∀ s ∈ Ico (0 : ℝ) 1, ‖invSheet G (s • w)‖ ≤ R1
  · obtain ⟨z,hz,he,hf⟩ := typeA_of_bounded hg hc hw.2.symm hs hw.1 h
    refine Or.inl ⟨z,?_,hz,he,hf⟩
    by_contra! hz'
    have hp := bonk_re_deriv_pos hg (mem_ball_zero_iff.mpr hz')
    simp [hf] at hp
  · push Not at h
    obtain ⟨a,ha,ha'⟩ := h
    exact .inr (caseB_of_reaches hg hc hw ha ha'.le)

end Choi
