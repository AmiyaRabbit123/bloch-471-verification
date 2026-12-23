module

public import Choi.Selection
public import Choi.Origin
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/- Choi, Section 10. Work modulo a full turn, lifting to real intervals only
   when measuring a covering arc. -/
@[expose] public section
noncomputable section
open Set Real
namespace Choi

def separation (a b : Angle) : ℝ := |(a - b).toReal|

lemma separation_le_pi (a b : Angle) : separation a b ≤ π :=
  Angle.abs_toReal_le_pi _

lemma separation_comm (a b : Angle) : separation a b = separation b a := by
  unfold separation
  rw [← neg_sub b a, Angle.abs_toReal_neg]

lemma separation_lift (a b : ℝ) : separation a b ≤ |a - b| := by
  rcases le_or_gt π |a - b| with h | h
  · exact (separation_le_pi _ _).trans h
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  rw [separation, ← Angle.coe_sub, Angle.toReal_coe_eq_self_iff.mpr ⟨hl,hr.le⟩]

lemma separation_triangle (a b c : Angle) : separation a c ≤ separation a b + separation b c := by
  have h := separation_lift (a-b).toReal (c-b).toReal
  rw [Angle.coe_toReal, Angle.coe_toReal, separation, sub_sub_sub_cancel_right] at h
  rw [separation_comm b c]
  exact h.trans (abs_sub _ _)

lemma separation_lower_of_near {a b c : Angle} {e : ℝ}
    (hab : separation a b = π) (hnear : separation c a ≤ e) :
    π - e ≤ separation c b := by
  have h := separation_triangle a c b
  rw [separation_comm a c] at h
  linarith

lemma separation_arg {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    separation x.arg y.arg = |(x/y).arg| := by
  rw [separation, ← Complex.arg_div_coe_angle hx hy, Complex.arg_coe_angle_toReal_eq_arg]

theorem caseA_nominal_separation {G : ℂ → ℂ} {w : ℂ} (ha : caseA G w)
    (hw : w ≠ 0) :
    ∃ z : ℂ, 1 / Real.sqrt 3 ≤ ‖z‖ ∧ ‖z‖ ≤ R1 ∧ G z = w ∧ deriv G z = 0 ∧
      separation w.arg z.arg = |(w/z).arg| := by
  rcases ha with ⟨z,hz,hR,hG,hd⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le a_pos hz)
  exact ⟨z,hz,hR,hG,hd,separation_arg hw hz0⟩

theorem caseA_nominal_bound {G : ℂ → ℂ} {w : ℂ} {e : ℝ}
    (ha : caseA G w) (hw : w ≠ 0)
    (hdev : ∀ z : ℂ, ‖z‖ ≤ R1 → deriv G z = 0 → |(G z/z).arg| ≤ e) :
    ∃ z : ℂ, 1 / Real.sqrt 3 ≤ ‖z‖ ∧ ‖z‖ ≤ R1 ∧ G z = w ∧ deriv G z = 0 ∧
      separation w.arg z.arg ≤ e := by
  rcases caseA_nominal_separation ha hw with ⟨z,hz,hR,hG,hd,hsep⟩
  refine ⟨z,hz,hR,hG,hd,?_⟩
  rw [hsep]
  rw [← hG]
  exact hdev z hR hd

theorem caseB_nominal_angle {G : ℂ → ℂ} {w : ℂ} (hb : caseB G w) :
    ∃ t z, FirstHit G w t ∧ z = invSheet G (t • w) ∧ ‖z‖ = R1 ∧
      G z = t • w ∧ deriv G z ≠ 0 ∧ 0 ≤ dot w (z * deriv G z) ∧
      ((G z).arg : Angle) = (w.arg : Angle) := by
  rcases hb with ⟨t,z,ht,hz,hR,hG,hd,hcone⟩
  have ht0 : 0 < t := ht.1.1
  refine ⟨t,z,ht,hz,hR,hG,hd,hcone,?_⟩
  rw [hG, Complex.real_smul, Complex.arg_real_mul w ht0]

theorem Obstacle.antipodal_angle {S : Set ℂ} {c x y : ℂ} (h : Obstacle S)
    (hc : c ∈ centers S) (hp : contact S c = {x,y}) : separation x.arg y.arg = π := by
  have hx : x ∈ contact S c := by rw [hp]; simp
  have hy : y ∈ contact S c := by rw [hp]; simp
  have hx0 := h.norm_pos hx.1
  have hy0 := h.norm_pos hy.1
  have he := eq_neg_of_add_eq_zero_left (h.antipodal hc hp)
  rw [← smul_neg, Complex.real_smul, Complex.real_smul] at he
  have ha : (x.arg : Angle) = (y.arg : Angle) + π := by
    rw [← Complex.arg_real_mul x hy0, he, Complex.arg_real_mul (-y) hx0,
      Complex.arg_neg_coe_angle (norm_pos_iff.mp hy0)]
  rw [separation, ha, add_sub_cancel_left, Angle.toReal_pi, abs_of_pos pi_pos]

lemma polar_dot (w : ℂ) (t : ℝ) :
    dot w ⟨cos t, sin t⟩ = ‖w‖ * Angle.cos ((w.arg : Angle) - (t : Angle)) := by
  rw [← Angle.coe_sub, Angle.cos_coe, cos_sub, mul_add, ← mul_assoc, ← mul_assoc,
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  rfl

/-- Every open semicircle misses at least one direction, even if the origin
    lies on an edge of the selected hull. -/
theorem outside_semicircle {A : Set ℂ} (hh : (0 : ℂ) ∈ convexHull ℝ A)
    (hn : ∀ w ∈ A, w ≠ 0) (t : ℝ) : ∃ w ∈ A, π/2 ≤ separation w.arg t := by
  obtain ⟨w,hw,hd⟩ := exists_nonpos_dot_of_mem_convexHull hh ⟨cos t, sin t⟩
  rw [polar_dot] at hd
  refine ⟨w,hw,le_of_not_gt fun h => hd.not_gt ?_⟩
  exact mul_pos (norm_pos_iff.mpr (hn w hw)) (Angle.cos_pos_iff_abs_toReal_lt_pi_div_two.mpr h)

/-- If directions are approximated within `e` by angles on one lifted arc,
    expanding both ends by `e` must yield at least half a turn. -/
theorem arc_span {A : Set ℂ} (hh : (0 : ℂ) ∈ convexHull ℝ A)
    (hn : ∀ w ∈ A, w ≠ 0) {l r e : ℝ}
    (cover : ∀ w ∈ A, ∃ a ∈ Icc l r, separation w.arg a ≤ e) : π ≤ r - l + 2*e := by
  obtain ⟨w,hw,hd⟩ := outside_semicircle hh hn ((l+r)/2)
  obtain ⟨a,⟨ha,hb⟩,he⟩ := cover w hw
  have h := separation_triangle w.arg a ((l+r)/2 : ℝ)
  have h' : |a - (l+r)/2| ≤ (r-l)/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [(separation_lift a ((l+r)/2)).trans h']

end Choi
