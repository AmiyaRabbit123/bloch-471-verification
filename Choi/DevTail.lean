module

public import Choi.DevResidual
public import Choi.CaseII
public import Mathlib.Analysis.Complex.ExponentialBounds

/- Choi Section 8. The unrounded residuals leave enough slack for a
   uniform geometric tail factor on the disk of radius 17/20. -/
@[expose] public section
noncomputable section
open Finset C57a
namespace Choi.ExactDual

lemma val_tau {q : ℝ} (hq : 0 ≤ q) (hr : q ≤ 17 / 20) :
    Order.val.tau q 59 ≤ q ^ 61 * 500 := by
  have hd : 3 / 20 ≤ 1 - q := by linarith
  have hd' : (3 / 20 : ℝ) ^ 2 ≤ (1 - q) ^ 2 := by gcongr
  change q ^ 61 * (((59 : ℕ) + 4 : ℝ) / (1-q) + q / (1-q)^2) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ((59 : ℕ) + 4 : ℝ) / (3/20) + (17/20) / (3/20)^2 := by gcongr
    _ ≤ 500 := by norm_num

lemma sample_tail (a : Row) (ha : a.valid = true) :
    ‖(a.sampleRow ha).term.c‖ * Order.val.tau ‖(a.sampleRow ha).z‖ 59 ≤
      500 * ((a.w : ℝ) * a.r ^ 61) / D ^ 62 := by
  have hz := a.norm_z ha
  have hr := hz.trans (a.radius ha)
  have hu : ‖a.u.point‖ ≤ 1 := (a.sampleRow ha).direction
  have hs : 0 ≤ 1 - ‖a.z.point‖ ^ 2 := by nlinarith [norm_nonneg a.z.point]
  have hc : ‖(a.sampleRow ha).term.c‖ ≤ (a.w : ℝ) / D := by
    simp only [Row.sampleRow, SampleRow.term, sample, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity : 0 ≤ (a.w : ℝ) / D) hs)]
    apply (mul_le_of_le_one_right (by positivity) hu).trans
    exact mul_le_of_le_one_right (by positivity) (by linarith [sq_nonneg ‖a.z.point‖])
  apply (mul_le_mul_of_nonneg_left (val_tau (norm_nonneg _) hr) (norm_nonneg _)).trans
  calc
    _ ≤ (a.w : ℝ) / D * (((a.r : ℝ) / D) ^ 61 * 500) := by gcongr
    _ = _ := by rw [div_pow]; ring

lemma samples_tail (xs : List Row) (h : xs.all Row.valid = true) :
    (∑ i, ‖(rows xs h i).term.c‖ * Order.val.tau ‖(rows xs h i).z‖ 59) ≤
      500 * (tailMass xs : ℝ) / D ^ 62 := by
  induction xs with
  | nil => simp [tailMass]
  | cons a xs ih =>
    have hh := h
    rw [List.all_cons, Bool.and_eq_true] at hh
    obtain ⟨ha,hx⟩ := hh
    change (∑ i : Fin (xs.length+1),
      ‖(rows (a::xs) h i).term.c‖ * Order.val.tau ‖(rows (a::xs) h i).z‖ 59) ≤ _
    rw [Fin.sum_univ_succ, tailMass, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_add, add_div]
    exact add_le_add (sample_tail a ha) (ih hx)

lemma special_tail : ‖coneCoeff‖ * Order.prim.tau ‖(R1 : ℂ)‖ 59 +
    ‖N.point‖ * Order.val.tau ‖(R1 : ℂ)‖ 59 ≤ 1 / 10000 := by
  have hc : ‖coneCoeff‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    norm_num [Complex.sq_norm, Complex.normSq_apply, coneCoeff]
  have hn : ‖N.point‖ ≤ 1 := by
    have h := N.bound (r := D) (by decide +kernel)
    simpa [div_self d_pos.ne'] using h
  rw [Complex.norm_real, Real.norm_of_nonneg (a_pos.trans a_small).le]
  have hp : 0 < 1 - R1 := by norm_num [R1]
  have hr : 0 < R1 := a_pos.trans a_small
  have h₁ : 0 ≤ Order.prim.tau R1 59 := by
    simp only [Order.tau, Order.potential, Order.mass, Order.ratio]; positivity
  have h₂ : 0 ≤ Order.val.tau R1 59 := by
    simp only [Order.tau, Order.potential]; positivity
  apply (add_le_add (mul_le_mul_of_nonneg_right hc h₁) (mul_le_mul_of_nonneg_right hn h₂)).trans
  norm_num [Order.tau, Order.potential, Order.mass, Order.ratio, R1]

theorem remainder_bound : remainder univ (terms samples samples_valid) 59 ≤ 5 / 2000 := by
  have hs := samples_tail samples samples_valid
  have ht : 1000 * 750 * (tailMass samples : ℝ) ≤ 2 * (D : ℝ) ^ 62 := by exact_mod_cast tail_check
  have hb : 500 * (tailMass samples : ℝ) / D ^ 62 ≤ 1 / 750 := by
    rw [div_le_div_iff₀ (pow_pos d_pos 62) (by norm_num)]
    linarith only [ht]
  have ha := hs.trans hb
  simp only [remainder, terms, Fintype.sum_option, constTerms, coneTerm, SampleRow.term,
    sample] at ha ⊢
  apply le_trans _ (show Real.exp 1 / 2 * (1 / 10000 + 1 / 750) ≤ 5 / 2000 by
    linarith [Real.exp_one_lt_three])
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← add_assoc]
  exact add_le_add special_tail ha

theorem cone_certificate : 1 / 2000 ≤ constLower (rows samples samples_valid) coneTerm N.point 59 := by
  change 1 / 2000 ≤ lower univ (terms samples samples_valid) 59 - _
  unfold lower
  linarith only [base_bound, residual_bound, remainder_bound]

end Choi.ExactDual

namespace Choi
open ExactDual

theorem typeADeviation {G : ℂ → ℂ} (hg : InBlochClass G) : TypeADeviation G :=
  typeADeviation_of_cone _ _ hg _ (le_trans (by norm_num) cone_certificate)

theorem cases_of_separation {G : ℂ → ℂ} (hg : ClosedClass G)
    (bad : blochRadius G < ENNReal.ofReal rho) (haa : TypeASeparation G) :
    ∃ c, ExtremeCenter (sheet G)ᶜ c ∧ (CaseI G c ∨ CaseII G c) :=
  choose_caseI_or_caseII hg bad (typeADeviation hg.1) haa

end Choi
