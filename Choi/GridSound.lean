module

public import Choi.GridDual

/- Soundness of the integer tests for f' and f''. -/
@[expose] public section
noncomputable section
open Finset Metric C57a
namespace Choi.ExactDual.Dual

variable (v : Dual) (h : v.good = true)

lemma valid (h : v.good = true) : v.xs.all Row.valid = true := (Bool.and_eq_true_iff.mp h).1

lemma sizes (h : v.good = true) :
    3 * v.s ≤ 2 * D ∧ v.t.sq ≤ (2*D)^2 ∧ v.n.sq ≤ (20*D)^2 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

def q := (v.s : ℝ) / D

lemma q_nonneg : 0 ≤ v.q := by unfold q; positivity

lemma q_le (h : v.good = true) : v.q ≤ 2 / 3 := by
  rw [q, div_le_div_iff₀ d_pos (by norm_num), mul_comm]
  exact_mod_cast (v.sizes h).1

def ord : Order := if v.second then .second else .first

def target (h : v.good = true) : Term := ⟨v.ord, v.q, v.t.point, by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg v.q_nonneg]
  exact (v.q_le h).trans_lt (by norm_num)⟩

def ts (h : v.good = true) := constTerms (rows v.xs (v.valid h)) (v.target h) v.n.point

private lemma clear_den (t n r m d : ℂ) (k : ℕ) (hd : d ≠ 0) (b : Bool) :
    t / d * (if b then Order.second else Order.first).kernel (r / d) k +
      (n / d * (r / d) ^ (k+2) + m / (d ^ 4 * d ^ (k+2))) =
    ((if b then ((k : ℂ)+2) * (k+1) * d^5 * r^k else (k+2) * d^4 * r^(k+1)) * t +
      (d^3 * r^(k+2) * n + m)) / d^(k+6) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Order.kernel, div_pow, pow_add d k]
    <;> field_simp

include h in
theorem residual_eq (j : ℕ) :
    residual univ (v.ts h) j = (v.num j).val / (D : ℂ) ^ (j+6) := by
  simp only [residual, ts, Fintype.sum_option, constTerms, target, SampleRow.term, sample]
  have hm := moments_eq (j+2) v.xs (v.valid h)
  simp only [SampleRow.term, sample] at hm
  simp only [Order.kernel] at *
  rw [hm]
  simp only [num, Pair.val_add, Pair.val_scale, Pair.point, q, ord]
  push_cast
  exact clear_den _ _ _ _ _ j d_ne v.second

include h in
theorem test_sound (j b : ℕ) (ht : v.test j b = true) :
    A j * ‖residual univ (v.ts h) j‖ ≤ (b : ℝ) / D := by
  have hd : (0 : ℝ) < aDen j := by unfold aDen; split <;> positivity
  have he := d_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, a_squared, v.residual_eq h, norm_div, norm_pow, Complex.norm_natCast,
    div_pow, Pair.norm_sq, div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity)
      (pow_pos d_pos 2), mul_comm ((b : ℝ)^2)]
  unfold test at ht
  exact_mod_cast of_decide_eq_true ht

include h in
theorem tests_sound (j : ℕ) (bs : List ℕ) (hc : v.tests j bs = true) :
    (∑ i ∈ range bs.length, A (j+i) * ‖residual univ (v.ts h) (j+i)‖) ≤
      (bs.sum : ℝ) / D := by
  induction bs generalizing j with
  | nil => simp
  | cons b bs ih =>
    rw [tests, Bool.and_eq_true] at hc
    rw [List.length_cons, sum_range_succ', List.sum_cons, Nat.cast_add, add_div, add_comm,
      Nat.add_zero]
    apply add_le_add (v.test_sound h j b hc.1)
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ih (j+1) hc.2

include h in
theorem base_eq : (constant univ (v.ts h)).re - (∑ i, (rows v.xs (v.valid h) i).κ) =
    ((v.n.x : ℝ) * D^3 + offset v.xs) / D^4 := by
  have ho := offset_eq v.xs (v.valid h)
  have hb : v.ord.base v.q = 0 := by unfold ord; split <;> rfl
  rw [sum_sub_distrib] at ho
  simp only [constant, ts, Fintype.sum_option, constTerms, target, SampleRow.term,
    sample, hb, mul_zero, zero_add]
  simp only [Order.base, mul_one, Complex.add_re, Complex.re_sum]
  simp only [SampleRow.term, sample] at ho
  rw [add_sub_assoc, ho, Pair.point, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  simp only [Pair.val]
  field_simp [d_pos]

end Choi.ExactDual.Dual
