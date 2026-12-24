module

public import Choi.DevChecks

/- Connecting the checked integer moments to the analytic certificate. -/
@[expose] public section
noncomputable section
open Finset
namespace Choi.ExactDual

lemma target_eq : coneCoeff = T.point := by
  apply Complex.ext <;> norm_num [coneCoeff, Pair.point, Pair.val, T, D, Complex.div_re,
    Complex.div_im, Complex.normSq_apply]

lemma radius_eq : (R1 : ℂ) = (R : ℂ) / D := by norm_num [R1, R, D]

lemma moments_eq (k : ℕ) (xs : List Row) (h : xs.all Row.valid = true) :
    (∑ i, (rows xs h i).term.c * (rows xs h i).z ^ k) =
      (moments k xs).val / ((D : ℂ) ^ 4 * D ^ k) := by
  induction xs with
  | nil =>
    have hz : (moments k []).val = 0 := by apply Complex.ext <;> simp [moments, Pair.val]
    simp [hz]
  | cons a xs ih =>
    have hh := h
    rw [List.all_cons, Bool.and_eq_true] at hh
    obtain ⟨ha,hx⟩ := hh
    change (∑ i : Fin (xs.length+1), (rows (a::xs) h i).term.c * (rows (a::xs) h i).z ^ k) = _
    rw [Fin.sum_univ_succ, moments, Pair.val_add, Pair.val_mul, Pair.val_pow, add_div]
    change (a.sampleRow ha).term.c * a.z.point ^ k +
      (∑ i, (rows xs hx i).term.c * (rows xs hx i).z ^ k) = _
    rw [ih hx, Row.coeff, Pair.point, div_pow, div_mul_div_comm]

def terms (xs : List Row) (h : xs.all Row.valid = true) := constTerms (rows xs h) coneTerm N.point

private lemma clear_den (t n r m d j : ℂ) (k : ℕ) (hd : d ≠ 0) (hj : j ≠ 0) :
    t / d * ((r / d) ^ (k + 3) / j) +
      (n / d * (r / d) ^ (k + 2) + m / (d ^ 4 * d ^ (k+2))) =
    (d ^ 2 * r ^ (k+3) * t + j * (d ^ 3 * r ^ (k+2) * n + m)) / (j * d ^ (k+6)) := by
  rw [div_pow, div_pow, pow_add d k 3, pow_add d k 2, pow_add d k 6]
  field_simp

theorem residual_eq (xs : List Row) (h : xs.all Row.valid = true) (j : ℕ) :
    residual univ (terms xs h) j = (numerator xs j).val / (denominator j : ℂ) := by
  simp only [residual, terms, Fintype.sum_option, constTerms, coneTerm, SampleRow.term,
    sample, Order.kernel]
  have hm := moments_eq (j+2) xs h
  simp only [SampleRow.term, sample] at hm
  rw [hm, target_eq, radius_eq]
  simp only [numerator, denominator, Pair.val_add, Pair.val_scale, Pair.point]
  push_cast
  exact clear_den _ _ _ _ _ _ j d_ne (by exact_mod_cast (show j+3 ≠ 0 by omega))

theorem checks_sound (xs : List Row) (h : xs.all Row.valid = true) (j : ℕ) (bs : List ℕ)
    (hc : checks xs j bs = true) :
    (∑ i ∈ range bs.length, A (j+i) * ‖residual univ (terms xs h) (j+i)‖) ≤
      (bs.sum : ℝ) / D := by
  induction bs generalizing j with
  | nil => simp
  | cons b bs ih =>
    rw [checks, Bool.and_eq_true] at hc
    rw [List.length_cons, sum_range_succ', List.sum_cons, Nat.cast_add, add_div, add_comm,
      Nat.add_zero, residual_eq]
    apply add_le_add (check_sound xs j b hc.1)
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ih (j+1) hc.2

theorem residual_bound :
    (∑ i ∈ range 59, A i * ‖residual univ (terms samples samples_valid) i‖) ≤ 2 / 1000 := by
  have h := checks_sound samples samples_valid 0 budgets residual_checks
  simp only [budget_count, Nat.zero_add] at h
  apply h.trans
  rw [div_le_div_iff₀ d_pos (by norm_num), mul_comm]
  exact_mod_cast sum_check

lemma offset_eq (xs : List Row) (h : xs.all Row.valid = true) :
    (∑ i, ((rows xs h i).term.c.re - (rows xs h i).κ)) = (offset xs : ℝ) / D ^ 4 := by
  induction xs with
  | nil => simp [offset]
  | cons a xs ih =>
    have hh := h
    rw [List.all_cons, Bool.and_eq_true] at hh
    obtain ⟨ha,hx⟩ := hh
    change (∑ i : Fin (xs.length+1),
      ((rows (a::xs) h i).term.c.re - (rows (a::xs) h i).κ)) = _
    rw [Fin.sum_univ_succ, offset]
    change ((a.sampleRow ha).term.c.re - (a.w : ℝ) / D) +
      (∑ i, ((rows xs hx i).term.c.re - (rows xs hx i).κ)) = _
    rw [ih hx, Row.coeff, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    simp only [Pair.val]
    push_cast
    field_simp [d_pos]

theorem base_eq (xs : List Row) (h : xs.all Row.valid = true) :
    (constant univ (terms xs h)).re - (∑ i, (rows xs h i).κ) = (base xs : ℝ) / D ^ 4 := by
  have ho := offset_eq xs h
  rw [sum_sub_distrib] at ho
  simp only [constant, terms, Fintype.sum_option, constTerms, coneTerm, SampleRow.term,
    sample, Order.base, mul_one, Complex.add_re, Complex.re_sum]
  simp only [SampleRow.term, sample] at ho
  rw [add_sub_assoc, add_sub_assoc, ho, base]
  norm_num [coneCoeff, R1, R, N, T, D, Pair.point, Pair.val, Complex.div_re, Complex.normSq_apply]
  ring

theorem base_bound : 5 / 1000 ≤ (constant univ (terms samples samples_valid)).re -
    ∑ i, (rows samples samples_valid i).κ := by
  rw [base_eq, div_le_div_iff₀ (by norm_num) (pow_pos d_pos 4), mul_comm _ (1000 : ℝ)]
  exact_mod_cast base_check

end Choi.ExactDual
