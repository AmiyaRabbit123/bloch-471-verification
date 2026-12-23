module

public import Choi.FirstHit
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Order.Interval.Set.Infinite

/- Section 4. A circle in the source separating the bounded lift from the
   unit circle gives a barrier for all nearby rays, including their tails. -/
@[expose] public section
noncomputable section
open C57a Metric Set Filter Topology
namespace Choi

variable {G : ℂ → ℂ} {c w : ℂ} {b : ℝ}

lemma finite_level (ha : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) 1)) (hne : G 0 ≠ w) :
    {z ∈ closedBall (0 : ℂ) 1 | G z = w}.Finite := by
  rcases ha.eqOn_or_eventually_ne_of_preconnected (analyticOnNhd_const (v := w))
      (convex_closedBall _ _).isPreconnected with he | he
  · exact (hne (he (mem_closedBall_self zero_le_one))).elim
  · exact ((isCompact_closedBall (0 : ℂ) 1).finite_sdiff_of_mem_codiscreteWithin
      (s := {z | G z ≠ w}) he).subset fun z hz => ⟨hz.1, fun hn => hn hz.2⟩

def barrier (G : ℂ → ℂ) (b : ℝ) : Set ℂ :=
  (sheet G ∩ invSheet G ⁻¹' ball (0 : ℂ) b) ∪ (G '' sphere (0 : ℂ) b)ᶜ

lemma barrier_open (hg : InBlochClass G) (hb : b < 1) : IsOpen (barrier G b) := by
  have p := maximal_patch hg
  refine (p.analytic.continuousOn.isOpen_inter_preimage p.opened isOpen_ball).union ?_
  refine ((isCompact_sphere _ _).image_of_continuousOn ?_).isClosed.isOpen_compl
  exact hg.1.continuousOn.mono fun z hz => mem_ball.mpr ((mem_sphere.mp hz).trans_lt hb)

/-- Membership in the radial core excludes even one crossing of the source
    circle. Near the endpoint it is the second open set that protects the lift. -/
theorem barrier_bound (hg : InBlochClass G) (hb : 0 < b)
    (hc : ‖c‖ < infDist c (sheet G)ᶜ) (hw : w ∈ contact (sheet G)ᶜ c)
    (hu : w ∈ core (barrier G b)) : ∀ t ∈ Ico (0 : ℝ) 1, ‖invSheet G (t • w)‖ ≤ b := by
  intro t ht
  have p := maximal_patch hg
  have hm (s : ℝ) (hs : s ∈ Icc 0 t) : s • w ∈ sheet G :=
    ball_infDist_compl_subset (radial_inside hc hw.2.symm hs.1 (hs.2.trans_lt ht.2))
  let f : ℝ → ℝ := fun s => ‖invSheet G (s • w)‖
  have hf : ContinuousOn f (Icc 0 t) := by
    intro s hs
    have ha : ContinuousAt (fun u : ℝ => u • w) s := by fun_prop
    exact ((p.analytic _ (hm s hs)).continuousAt.comp (f := fun u : ℝ => u • w) ha).norm.continuousWithinAt
  by_contra! hn
  have h0 : f 0 ≤ b := by simpa [f, p.fixed] using hb.le
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.1 hf (show b ∈ Icc (f 0) (f t) from ⟨h0,hn.le⟩)
  rcases hu s ⟨hs.1, hs.2.trans ht.2.le⟩ with h | h
  · exact he.not_lt (mem_ball_zero_iff.mp h.2)
  · apply h
    refine ⟨invSheet G (s • w), ?_, p.right _ (hm s hs)⟩
    rw [mem_sphere, dist_zero_right]
    exact he

def visible (S : Set ℂ) (w : ℂ) : Prop := ∃ c, ‖c‖ < infDist c S ∧ w ∈ contact S c

/-- A ray that never leaves the radius R1 gives an isolated contact among
    *all* admissible centers, not just among the contacts of its own disk. -/
theorem isolated_of_bounded (hg : ClosedClass G) (hc : ‖c‖ < infDist c (sheet G)ᶜ)
    (hw : w ∈ contact (sheet G)ᶜ c)
    (h : ∀ s ∈ Ico (0 : ℝ) 1, ‖invSheet G (s • w)‖ ≤ R1) :
    ∀ᶠ y in 𝓝 w, visible (sheet G)ᶜ y → y = w := by
  have p := maximal_patch hg.1
  have hw0 : G 0 ≠ w := by rw [hg.1.2.1]; exact fun he => hw.1 (he ▸ p.origin)
  obtain ⟨b, ⟨hbl, hbu⟩, hn⟩ := (Ioo_infinite (show R1 < 1 by unfold R1; norm_num)).exists_notMem_finite
    ((finite_level hg.2 hw0).image (fun z => ‖z‖))
  have hb : 0 < b := lt_trans (by unfold R1; norm_num) hbl
  have hu : w ∈ core (barrier G b) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | ht'
    · rw [one_smul]
      right
      rintro ⟨z,hz,hz'⟩
      rw [mem_sphere, dist_zero_right] at hz
      exact hn ⟨z, ⟨mem_closedBall_zero_iff.mpr (hz.trans_le hbu.le),hz'⟩,hz⟩
    · exact Or.inl ⟨ball_infDist_compl_subset (radial_inside hc hw.2.symm ht.1 ht'),
        mem_ball_zero_iff.mpr ((h t ⟨ht.1,ht'⟩).trans_lt hbl)⟩
  let K := G '' {z ∈ closedBall (0 : ℂ) 1 | deriv G z = 0}
  have hK : K.Finite := (finite_level hg.2.deriv (by rw [hg.1.2.2.1]; exact one_ne_zero)).image G
  have hk : w ∈ (K \ {w})ᶜ := fun hx => hx.2 rfl
  filter_upwards [(core_open (barrier_open hg.1 hbu)).mem_nhds hu,
    (hK.sdiff.isClosed.isOpen_compl).mem_nhds hk] with y hy hnot
  rintro ⟨d,hd,hy'⟩
  obtain ⟨z,hz,he,hf⟩ := critical_of_bounded hg.1 hd hy'.2.symm ball_infDist_compl_subset
    hy'.1 hbu (barrier_bound hg.1 hb hd hy' hy)
  by_contra hne
  exact hnot ⟨⟨z,⟨mem_closedBall_zero_iff.mpr (hz.trans hbu.le),hf⟩,he⟩, hne⟩

theorem isolated_of_not_caseB (hg : ClosedClass G) (hc : ‖c‖ < infDist c (sheet G)ᶜ)
    (hw : w ∈ contact (sheet G)ᶜ c) (hn : ¬caseB G w) :
    ∀ᶠ y in 𝓝 w, visible (sheet G)ᶜ y → y = w := by
  refine isolated_of_bounded hg hc hw fun t ht => ?_
  exact le_of_not_gt fun h => hn (caseB_of_reaches hg.1 hc hw ht h.le)

end Choi
