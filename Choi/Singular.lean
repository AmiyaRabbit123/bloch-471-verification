module

public import Choi.Sheet

/- Choi, Sections 4-5. A cluster point suffices for the type A conclusion;
   the stronger assertion of uniqueness of the full radial limit is not needed. -/
@[expose] public section
noncomputable section
open C57a Set Complex Metric Filter Topology
namespace Choi

def core (U : Set ℂ) := {z : ℂ | ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ U}

theorem core_open {U : Set ℂ} (hu : IsOpen U) : IsOpen (core U) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  let f : ℝ × ℂ → ℂ := fun x => x.1 • x.2
  have hf : Continuous f := by unfold f; fun_prop
  have hp : Icc (0 : ℝ) 1 ×ˢ {z} ⊆ f ⁻¹' U := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    change w = z at hw
    subst w
    exact hz t ht
  obtain ⟨V,W,_,ho,hv,hw,hs⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hu.preimage hf) hp
  exact ⟨W, fun w h t ht => hs (show (t,w) ∈ V ×ˢ W from ⟨hv ht,h⟩),ho,hw rfl⟩

theorem core_star (U : Set ℂ) : StarConvex ℝ 0 (core U) := by
  intro z hz a b ha hb hab t ht
  rw [smul_zero, zero_add, smul_smul]
  exact hz _ ⟨mul_nonneg ht.1 hb, (mul_le_mul_of_nonneg_right ht.2 hb).trans (by linarith)⟩

variable {G f g : ℂ → ℂ} {D U : Set ℂ} {c w : ℂ} {r : ℝ}

lemma Branch.union (p : Branch G D f) (q : Branch G U g) (he : EqOn f g (D ∩ U)) :
    ∃ h, Branch G (D ∪ U) h ∧ EqOn h f D := by
  classical
  let h := D.piecewise f g
  have h1 : EqOn h f D := fun x hx => by simp [h, hx]
  have h2 : EqOn h g U := by
    intro x hx
    by_cases hd : x ∈ D
    · exact (h1 hd).trans (he ⟨hd,hx⟩)
    · simp [h,hd]
  refine ⟨h,⟨p.opened.union q.opened,?_,?_,?_⟩,h1⟩
  · rintro x (hx|hx)
    · exact (p.analytic x hx).congr (eventually_of_mem (p.opened.mem_nhds hx) fun _ hy => (h1 hy).symm)
    · exact (q.analytic x hx).congr (eventually_of_mem (q.opened.mem_nhds hx) fun _ hy => (h2 hy).symm)
  · rintro x (hx|hx)
    · rw [h1 hx]; exact p.inside hx
    · rw [h2 hx]; exact q.inside hx
  · rintro x (hx|hx)
    · rw [h1 hx]; exact p.right x hx
    · rw [h2 hx]; exact q.right x hx

lemma radial_inside (hc : ‖c‖ < r) (hw : dist c w = r) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    t • w ∈ ball c r := by
  have h0 : (0 : ℂ) ∈ interior (ball c r) := by
    rw [isOpen_ball.interior_eq, mem_ball, dist_zero_left]; exact hc
  have h1 : w ∈ closure (ball c r) := by
    rw [closure_ball _ ((norm_nonneg c).trans_lt hc).ne', mem_closedBall, dist_comm, hw]
  have h := (convex_ball c r).combo_interior_closure_mem_interior h0 h1
    (sub_pos.mpr hu) ht (sub_add_cancel 1 t)
  simpa using interior_subset h

theorem no_extension (hg : InBlochClass G) (hc : ‖c‖ < r) (hw : dist c w = r)
    (hs : ball c r ⊆ sheet G) (hn : w ∉ sheet G) (q : Branch G U g) (hu : w ∈ U)
    (he : EqOn (invSheet G) g (ball c r ∩ U)) : False := by
  have p := maximal_patch hg
  have hp : Branch G (ball c r) (invSheet G) :=
    ⟨isOpen_ball,p.analytic.mono hs, fun _ h => p.inside (hs h),fun _ h => p.right _ (hs h)⟩
  obtain ⟨h,ph,hh⟩ := hp.union q he
  have h0 : (0 : ℂ) ∈ ball c r := by rwa [mem_ball, dist_zero_left]
  have hm : core (ball c r ∪ U) ⊆ ball c r ∪ U := fun x hx => by simpa using hx 1 (right_mem_Icc.mpr zero_le_one)
  apply hn
  refine ⟨core (ball c r ∪ U), h, ⟨⟨core_open ph.opened, ph.analytic.mono hm,
    fun _ hx => ph.inside (hm hx), fun _ hx => ph.right _ (hm hx)⟩, core_star _,
    fun t _ => by simpa using (Or.inl h0 : (0 : ℂ) ∈ ball c r ∪ U),
    (hh h0).trans p.fixed⟩, ?_⟩
  intro t ht
  rcases ht.2.eq_or_lt with heq|hlt
  · subst t; rw [one_smul]; exact Or.inr hu
  · exact Or.inl (radial_inside hc hw ht.1 hlt)

/-- If regular preimages accumulate in the open disk, a branch continues
    across the putative singular point. -/
theorem critical_cluster (hg : InBlochClass G) (hc : ‖c‖ < r) (hw : dist c w = r)
    (hs : ball c r ⊆ sheet G) (hn : w ∉ sheet G) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {x : ℕ → ℂ} (hx : ∀ n, x n ∈ ball c r) (hl : Tendsto x atTop (𝓝 w))
    (hl' : Tendsto (invSheet G ∘ x) atTop (𝓝 z)) : G z = w ∧ deriv G z = 0 := by
  have p := maximal_patch hg
  have he : G z = w := by
    have h := ((hg.1.analyticOnNhd isOpen_ball z hz).continuousAt.tendsto.comp hl')
    exact tendsto_nhds_unique (h.congr (f₂ := x) fun n => p.right _ (hs (hx n))) hl
  refine ⟨he, ?_⟩
  by_contra dne
  obtain ⟨δ,hδ,g,q,_,hleft⟩ := local_branch hg hz dne
  rw [he] at q
  apply no_extension hg hc hw hs hn q (mem_ball_self hδ)
  have hi : IsOpen (ball c r ∩ ball w δ) := isOpen_ball.inter isOpen_ball
  obtain ⟨n,hn1,hn2⟩ := ((hl.eventually (ball_mem_nhds _ hδ)).and (hl'.eventually
    (eventually_eventually_nhds.mpr hleft))).exists
  have hmem : x n ∈ ball c r ∩ ball w δ := ⟨hx n,hn1⟩
  refine (p.analytic.mono (inter_subset_left.trans hs)).eqOn_of_preconnected_of_eventuallyEq
    (q.analytic.mono inter_subset_right) ((convex_ball c r).inter (convex_ball w δ)).isPreconnected hmem ?_
  have hcont := (p.analytic _ (hs (hx n))).continuousAt
  filter_upwards [hcont.eventually hn2, hi.mem_nhds hmem] with y hy hym
  rw [p.right y (hs hym.1)] at hy
  exact hy.symm

def R1 : ℝ := 692060 / 2^20

theorem critical_of_bounded (hg : InBlochClass G) (hc : ‖c‖ < r) (hw : dist c w = r)
    (hs : ball c r ⊆ sheet G) (hn : w ∉ sheet G)
    {b : ℝ} (hb1 : b < 1) (hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖invSheet G (t • w)‖ ≤ b) :
    ∃ z : ℂ, ‖z‖ ≤ b ∧ G z = w ∧ deriv G z = 0 := by
  let t : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ)+1)
  have ht (n : ℕ) : t n ∈ Ico (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr (by simp))
    · exact sub_lt_self _ (by positivity : 0 < 1 / ((n : ℝ)+1))
  let x : ℕ → ℂ := fun n => t n • w
  have hl : Tendsto x atTop (𝓝 w) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [x,t] using h.smul (tendsto_const_nhds (x := w))
  have hb' : ∀ n, (invSheet G ∘ x) n ∈ closedBall (0 : ℂ) b :=
    fun n => mem_closedBall_zero_iff.mpr (hb _ (ht n))
  obtain ⟨z,hz,φ,hφ,hl'⟩ := (isCompact_closedBall (0 : ℂ) b).tendsto_subseq hb'
  have hz' := mem_closedBall_zero_iff.mp hz
  refine ⟨z,hz',critical_cluster hg hc hw hs hn (mem_ball_zero_iff.mpr
    (hz'.trans_lt hb1)) (x := x ∘ φ) ?_ (hl.comp hφ.tendsto_atTop) hl'⟩
  exact fun n => radial_inside hc hw (ht (φ n)).1 (ht (φ n)).2

theorem typeA_of_bounded (hg : InBlochClass G) (hc : ‖c‖ < r) (hw : dist c w = r)
    (hs : ball c r ⊆ sheet G) (hn : w ∉ sheet G)
    (hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖invSheet G (t • w)‖ ≤ R1) :
    ∃ z : ℂ, ‖z‖ ≤ R1 ∧ G z = w ∧ deriv G z = 0 :=
  critical_of_bounded hg hc hw hs hn (by unfold R1; norm_num) hb

end Choi
