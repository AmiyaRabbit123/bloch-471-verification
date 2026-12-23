module

public import Choi.Leaf
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.Topology

/- Choi, Section 4: use the complement of the glued sheet as the closed
   obstacle set. The distance is then continuous on the entire plane. -/
@[expose] public section
noncomputable section
open Set Complex Metric Filter Topology
namespace Choi

def dot (x y : ℂ) : ℝ := x.re*y.re + x.im*y.im

def power (S : Set ℂ) (c : ℂ) : ℝ := infDist c S ^ 2 - ‖c‖ ^ 2
def contact (S : Set ℂ) (c : ℂ) := {w | w ∈ S ∧ infDist c S = dist c w}
def centers (S : Set ℂ) := {c | ∀ z, power S z ≤ power S c}

lemma continuous_power (S : Set ℂ) : Continuous (power S) :=
  ((continuous_infDist_pt S).pow 2).sub (continuous_norm.pow 2)

lemma dist_power (c w : ℂ) : dist c w ^ 2 - ‖c‖ ^ 2 = ‖w‖ ^ 2 - 2 * dot w c := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, dot]
  ring

lemma power_le {S : Set ℂ} {w : ℂ} (hw : w ∈ S) (c : ℂ) :
    power S c ≤ ‖w‖^2 - 2*dot w c := by
  rw [← dist_power, power]
  exact sub_le_sub (pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hw) 2) le_rfl

lemma contact_power {S : Set ℂ} {c w : ℂ} (hw : w ∈ contact S c) :
    power S c = ‖w‖^2 - 2*dot w c := by
  rw [power, hw.2, dist_power]

lemma compact_contact {S : Set ℂ} (hs : IsClosed S) (c : ℂ) : IsCompact (contact S c) := by
  have he : contact S c = S ∩ sphere c (infDist c S) := by
    ext w
    simp only [contact, mem_ofPred_eq, mem_inter_iff, mem_sphere, dist_comm w c, eq_comm]
  rw [he]
  exact (isCompact_sphere _ _).inter_left hs

lemma convex_centers {S : Set ℂ} (hs : IsClosed S) (hne : S.Nonempty) :
    Convex ℝ (centers S) := by
  intro x hx y hy a b ha hb hab z
  obtain ⟨w, hw, he⟩ := hs.exists_infDist_eq_dist hne (a • x + b • y)
  rw [contact_power (S := S) (w := w) ⟨hw, he⟩]
  have hx' := mul_le_mul_of_nonneg_left ((hx z).trans (power_le hw x)) ha
  have hy' := mul_le_mul_of_nonneg_left ((hy z).trans (power_le hw y)) hb
  calc
    _ = a * power S z + b * power S z := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := le_trans (add_le_add hx' hy') (by
      apply le_of_eq
      simp only [dot, add_re, add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      linear_combination ‖w‖^2 * hab)

structure Obstacle (S : Set ℂ) : Prop where
  closed : IsClosed S
  hasPoint : S.Nonempty
  clear : 0 < infDist 0 S
  small : ∀ c : ℂ, ‖c‖ < infDist c S → infDist c S < rho

variable {S : Set ℂ}

lemma Obstacle.admissible (h : Obstacle S) {c : ℂ} (hc : power S 0 ≤ power S c) :
    ‖c‖ < infDist c S := by
  simp only [power, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hc
  nlinarith [sq_pos_of_pos h.clear, norm_nonneg c, infDist_nonneg (x := c) (s := S)]

theorem Obstacle.exists_center (h : Obstacle S) : (centers S).Nonempty := by
  have h0 : (0 : ℂ) ∈ closedBall 0 rho := mem_closedBall_self (by unfold rho; norm_num)
  obtain ⟨c, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) rho).exists_isMaxOn
    ⟨0, h0⟩ (continuous_power S).continuousOn
  refine ⟨c, fun z => ?_⟩
  rcases le_total (power S z) (power S 0) with hz | hz
  · exact hz.trans (hmax h0)
  · have h1 := h.admissible hz
    exact hmax (mem_closedBall_zero_iff.mpr (h1.trans (h.small z h1)).le)

theorem Obstacle.compact_centers (h : Obstacle S) : IsCompact (centers S) := by
  apply (isCompact_closedBall (0 : ℂ) rho).of_isClosed_subset
  · have he : centers S = ⋂ z, {c : ℂ | power S z ≤ power S c} := by ext; simp [centers]
    rw [he]
    exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_power S)
  · intro c hc
    have h1 := h.admissible (hc 0)
    exact mem_closedBall_zero_iff.mpr (h1.trans (h.small c h1)).le

/-- The property of an extreme point needed in the two-contact argument:
    no nonzero displacement in both directions stays in K. -/
theorem Obstacle.exists_extreme (h : Obstacle S) :
    ∃ c ∈ centers S, ∀ v : ℂ, c+v ∈ centers S → c-v ∈ centers S → v = 0 := by
  obtain ⟨c, hc, hm⟩ := h.compact_centers.exists_isMaxOn h.exists_center continuous_norm.continuousOn
  refine ⟨c, hc, fun v hp hn => ?_⟩
  have he : ‖c+v‖^2 + ‖c-v‖^2 = 2*‖c‖^2 + 2*‖v‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im]
    ring
  have hp' := pow_le_pow_left₀ (norm_nonneg _) (hm hp) 2
  have hn' := pow_le_pow_left₀ (norm_nonneg _) (hm hn) 2
  exact norm_eq_zero.mp (by nlinarith)

/-- For every direction some contact has nonnegative projection. This is
    the no-open-semicircle conclusion used in the angular case split. -/
theorem Obstacle.contact_direction (h : Obstacle S) {c : ℂ} (hc : c ∈ centers S) (v : ℂ) :
    ∃ w ∈ contact S c, 0 ≤ dot w v := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  let x : ℕ → ℂ := fun n => c + t n • v
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx : Tendsto x atTop (𝓝 c) := by
    simpa [x] using (tendsto_const_nhds (x := c)).add (ht.smul (tendsto_const_nhds (x := v)))
  choose w hw hd using fun n => h.closed.exists_infDist_eq_dist h.hasPoint (x n)
  have proj (n : ℕ) : 0 ≤ dot (w n) v := by
    have h1 := (hc (x n)).trans (power_le (hw n) c)
    rw [contact_power (S := S) (w := w n) ⟨hw n, hd n⟩] at h1
    have hid : dot (w n) (x n) = dot (w n) c + t n * dot (w n) v := by
      simp only [dot, x, add_re, add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hid] at h1
    have ht' : 0 < t n := by unfold t; positivity
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t n * dot (w n) v) ht'
  have hclear : ‖c‖ < infDist c S := h.admissible (hc 0)
  have hsmall := hx.norm.eventually_lt ((continuous_infDist_pt S).continuousAt.tendsto.comp hx) hclear
  have hb : ∀ᶠ n in atTop, w n ∈ closedBall (0 : ℂ) (2*rho) := by
    filter_upwards [hsmall] with n hn
    have hu := h.small (x n) hn
    rw [mem_closedBall_zero_iff]
    have hh := dist_triangle (0 : ℂ) (x n) (w n)
    rw [dist_zero_left, dist_zero_left, ← hd n] at hh
    change ‖x n‖ < infDist (x n) S at hn
    linarith
  obtain ⟨u, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) (2*rho)).tendsto_subseq' hb.frequently
  have hx' := hx.comp hφ.tendsto_atTop
  refine ⟨u, ⟨h.closed.mem_of_tendsto hlim (.of_forall fun n => hw (φ n)), ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (((continuous_infDist_pt S).tendsto c).comp hx')
      ((hx'.dist hlim).congr (fun n => (hd (φ n)).symm))
  · have hdot : Continuous (fun z => dot z v) := by unfold dot; fun_prop
    exact ge_of_tendsto ((hdot.tendsto u).comp hlim) (.of_forall fun n => proj (φ n))

end Choi
