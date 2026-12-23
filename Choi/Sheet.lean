module

public import Choi.EmptyDisc
public import Choi.Landau
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/- The largest star-shaped sheet based at zero. This gives one global
   closed obstacle set, without any choice of a function at the boundary. -/
@[expose] public section
noncomputable section
open C57a Set Complex Metric Filter Topology
namespace Choi

structure Branch (G : ℂ → ℂ) (D : Set ℂ) (h : ℂ → ℂ) : Prop where
  opened : IsOpen D
  analytic : AnalyticOnNhd ℂ h D
  inside : MapsTo h D (ball 0 1)
  right : ∀ w ∈ D, G (h w) = w

structure Patch (G : ℂ → ℂ) (D : Set ℂ) (h : ℂ → ℂ) : Prop extends Branch G D h where
  star : StarConvex ℝ 0 D
  origin : 0 ∈ D
  fixed : h 0 = 0

variable {G h g : ℂ → ℂ} {D U : Set ℂ}

theorem local_branch (hg : InBlochClass G) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hn : deriv G z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ h, Branch G (ball (G z) r) h ∧ h (G z) = z ∧
      ∀ᶠ x in 𝓝 z, h (G x) = x := by
  have ha := hg.1.analyticOnNhd isOpen_ball z hz
  let f := ha.hasStrictDerivAt.localInverse G (deriv G z) z hn
  have h1 : ∀ᶠ x in 𝓝 z, f (G x) = x := ha.hasStrictDerivAt.eventually_left_inverse hn
  have h2 : ∀ᶠ x in 𝓝 (G z), G (f x) = x := ha.hasStrictDerivAt.eventually_right_inverse hn
  have h3 : AnalyticAt ℂ f (G z) := ha.analyticAt_localInverse hn
  have h4 : ∀ᶠ x in 𝓝 (G z), f x ∈ ball (0 : ℂ) 1 :=
    h3.continuousAt (isOpen_ball.mem_nhds (h1.self_of_nhds.symm ▸ hz : f (G z) ∈ ball 0 1))
  have h5 : ∀ᶠ x in 𝓝 (G z), AnalyticAt ℂ f x := (isOpen_analyticAt ℂ f).mem_nhds h3
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (h5.and (h4.and h2))
  exact ⟨r, hr, f, ⟨isOpen_ball, fun _ hx => (hsub hx).1,
    fun _ hx => (hsub hx).2.1, fun _ hx => (hsub hx).2.2⟩, h1.self_of_nhds, h1⟩

theorem origin_patch (hg : InBlochClass G) : ∃ D h, Patch G D h := by
  obtain ⟨r, hr, f, hf, he, _⟩ := local_branch hg (mem_ball_self zero_lt_one)
    (by rw [hg.2.2.1]; exact one_ne_zero)
  rw [hg.2.1] at hf he
  exact ⟨_, _, ⟨hf, (convex_ball _ _).starConvex (mem_ball_self hr), mem_ball_self hr, he⟩⟩

theorem Patch.unique (hg : InBlochClass G) (p : Patch G D h) (q : Patch G U g) :
    EqOn h g (D ∩ U) := by
  have ha := hg.1.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)
  have hn : deriv G 0 ≠ 0 := by rw [hg.2.2.1]; exact one_ne_zero
  have hi := ha.hasStrictDerivAt.eventually_left_inverse hn
  have hp := (p.analytic 0 p.origin).continuousAt
  have hq := (q.analytic 0 q.origin).continuousAt
  rw [ContinuousAt, p.fixed] at hp
  rw [ContinuousAt, q.fixed] at hq
  have h0 : 0 ∈ D ∩ U := ⟨p.origin,q.origin⟩
  apply (p.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (q.analytic.mono inter_subset_right) ((p.star.inter q.star).isPathConnected h0).isConnected.isPreconnected h0
  filter_upwards [hp.eventually hi, hq.eventually hi, (p.opened.inter q.opened).mem_nhds h0]
    with x hx hy hm
  rw [p.right x hm.1] at hx
  rw [q.right x hm.2] at hy
  exact hx.symm.trans hy

def sheet (G : ℂ → ℂ) := {z | ∃ D h, Patch G D h ∧ z ∈ D}

def invSheet (G : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ sheet G then hz.choose_spec.choose z else 0

theorem Patch.agree (hg : InBlochClass G) (p : Patch G D h) : EqOn (invSheet G) h D := by
  classical
  intro z hz
  have hs : z ∈ sheet G := ⟨D,h,p,hz⟩
  rw [invSheet, dite_eq_left hs]
  exact Patch.unique hg hs.choose_spec.choose_spec.1 p ⟨hs.choose_spec.choose_spec.2,hz⟩

theorem maximal_patch (hg : InBlochClass G) : Patch G (sheet G) (invSheet G) := by
  obtain ⟨D,h,p⟩ := origin_patch hg
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨D,h,p,p.origin⟩, (p.agree hg p.origin).trans p.fixed⟩
  · apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨U,g,q,hz⟩
    exact ⟨U, fun x hx => ⟨U,g,q,hx⟩,q.opened,hz⟩
  · rintro z ⟨U,g,q,hz⟩
    exact (q.analytic z hz).congr (eventually_of_mem (q.opened.mem_nhds hz)
      fun _ hx => (q.agree hg hx).symm)
  · rintro z ⟨U,g,q,hz⟩
    rw [q.agree hg hz]; exact q.inside hz
  · rintro z ⟨U,g,q,hz⟩
    rw [q.agree hg hz]; exact q.right z hz
  · rintro z ⟨U,g,q,hz⟩ a b ha hb hab
    exact ⟨U,g,q,q.star hz ha hb hab⟩

lemma Branch.disk {c : ℂ} {r : ℝ} (p : Branch G D h) (hr : 0 < r) (hs : ball c r ⊆ D) :
    HasSchlichtDisk G r := by
  have hi : InjOn h (ball c r) := fun x hx y hy he =>
    (p.right x (hs hx)).symm.trans ((congrArg G he).trans (p.right y (hs hy)))
  have ho : IsOpen (h '' ball c r) := by
    rcases (p.analytic.mono hs).is_constant_or_isOpen (convex_ball c r).isPreconnected with hc | hc
    · obtain ⟨w, hw⟩ := hc
      let x := c + Complex.ofReal (r/2)
      have hx : x ∈ ball c r := by
        rw [mem_ball_iff_norm, show x - c = Complex.ofReal (r/2) by unfold x; abel,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have hne : x ≠ c := by simp [x, hr.ne']
      exact False.elim (hne (hi hx (mem_ball_self hr) ((hw x hx).trans (hw c (mem_ball_self hr)).symm)))
    · exact hc _ (Subset.rfl) isOpen_ball
  refine ⟨c, _, ho, image_subset_iff.mpr (fun x hx => p.inside (hs hx)), ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [p.right _ (hs hx), p.right _ (hs hy)] at he
    rw [he]
  · intro w hw
    exact ⟨h w, ⟨w,hw,rfl⟩, p.right _ (hs hw)⟩

theorem sheet_obstacle (hg : InBlochClass G) (bad : blochRadius G < ENNReal.ofReal rho) :
    Obstacle (sheet G)ᶜ := by
  have p := maximal_patch hg
  have radius {c : ℂ} {r : ℝ} (hr : 0 < r) (hs : ball c r ⊆ sheet G) : r < rho := by
    have hle : ENNReal.ofReal r ≤ blochRadius G :=
      le_iSup_of_le r (le_iSup_of_le (p.toBranch.disk hr hs) le_rfl)
    exact lt_of_not_ge fun h => bad.not_ge ((ENNReal.ofReal_le_ofReal h).trans hle)
  have hn : (sheet G)ᶜ.Nonempty := by
    by_contra h
    have hs : ball (0 : ℂ) rho ⊆ sheet G := fun x _ => by
      by_contra hx; exact h ⟨x,hx⟩
    exact (radius (by unfold rho; norm_num) hs).false
  exact ⟨p.opened.isClosed_compl, hn, (p.opened.isClosed_compl.notMem_iff_infDist_pos hn).mp
    (fun h => h p.origin), fun c hc => radius ((norm_nonneg c).trans_lt hc) ball_infDist_compl_subset⟩

end Choi
