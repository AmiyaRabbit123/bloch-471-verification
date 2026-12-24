module

public import Choi.GridSound

/- The same 80th-order truncation is used for every grid witness here. -/
@[expose] public section
noncomputable section
open Finset C57a
namespace Choi.ExactDual.Dual

private lemma val_bound {q : ℝ} (hq : 0 ≤ q) (hr : q ≤ 17 / 20) :
    Order.val.tau q 79 ≤ q ^ 81 * 600 := by
  have hd : 3 / 20 ≤ 1 - q := by linarith
  have hd' : (3 / 20 : ℝ) ^ 2 ≤ (1 - q) ^ 2 := by gcongr
  change q ^ 81 * (((79 : ℕ) + 4 : ℝ) / (1-q) + q / (1-q)^2) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ((79 : ℕ) + 4 : ℝ) / (3/20) + (17/20) / (3/20)^2 := by gcongr
    _ ≤ 600 := by norm_num

private lemma row_bound (a : Row) (ha : a.valid = true) :
    ‖(a.sampleRow ha).term.c‖ * Order.val.tau ‖(a.sampleRow ha).z‖ 79 ≤
      600 * ((a.w : ℝ) * a.r ^ 81) / D ^ 82 := by
  have hz := a.norm_z ha
  have hr := hz.trans (a.radius ha)
  have hu : ‖a.u.point‖ ≤ 1 := (a.sampleRow ha).direction
  have hs : 0 ≤ 1 - ‖a.z.point‖ ^ 2 := by nlinarith [norm_nonneg a.z.point]
  have hc : ‖(a.sampleRow ha).term.c‖ ≤ (a.w : ℝ) / D := by
    simp only [Row.sampleRow, SampleRow.term, sample, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity : 0 ≤ (a.w : ℝ) / D) hs)]
    apply (mul_le_of_le_one_right (by positivity) hu).trans
    exact mul_le_of_le_one_right (by positivity) (by linarith [sq_nonneg ‖a.z.point‖])
  apply (mul_le_mul_of_nonneg_left (val_bound (norm_nonneg _) hr) (norm_nonneg _)).trans
  calc
    _ ≤ (a.w : ℝ) / D * (((a.r : ℝ) / D) ^ 81 * 600) := by gcongr
    _ = _ := by rw [div_pow]; ring

private lemma rows_bound (xs : List Row) (h : xs.all Row.valid = true) :
    (∑ i, ‖(rows xs h i).term.c‖ * Order.val.tau ‖(rows xs h i).z‖ 79) ≤
      600 * (mass81 xs : ℝ) / D ^ 82 := by
  induction xs with
  | nil => simp [mass81]
  | cons a xs ih =>
    have hh := h
    rw [List.all_cons, Bool.and_eq_true] at hh
    obtain ⟨ha,hx⟩ := hh
    change (∑ i : Fin (xs.length+1),
      ‖(rows (a::xs) h i).term.c‖ * Order.val.tau ‖(rows (a::xs) h i).z‖ 79) ≤ _
    rw [Fin.sum_univ_succ, mass81, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_add, add_div]
    exact add_le_add (row_bound a ha) (ih hx)

variable (v : Dual) (h : v.good = true)
include h

lemma ratio : v.ord.ratio v.q 79 ≤ 3 / 4 := by
  unfold ord
  split <;> norm_num [Order.ratio] <;> linarith [v.q_le h]

private lemma special : ‖v.t.point‖ * v.ord.tau v.q 79 +
    ‖v.n.point‖ * Order.val.tau v.q 79 ≤ 1 / 10000 := by
  have ht : ‖v.t.point‖ ≤ 2 := by
    apply (v.t.bound (r := 2*D) (v.sizes h).2.1).trans
    norm_num [D]
  have hn : ‖v.n.point‖ ≤ 20 := by
    apply (v.n.bound (r := 20*D) (v.sizes h).2.2).trans
    norm_num [D]
  have hz := v.q_nonneg
  have hq := v.q_le h
  have hp : 1 / 4 ≤ 1 - v.ord.ratio v.q 79 := by linarith [v.ratio h]
  have hm : v.ord.mass v.q 79 ≤ 1 / 100000 := by
    unfold ord
    split
    · simp only [Order.mass]
      apply le_trans (b := ((79 : ℕ)+4 : ℝ) * (79+2) * (79+1) * (2/3)^79) (by gcongr <;> norm_num)
      norm_num
    · simp only [Order.mass]
      apply le_trans (b := ((79 : ℕ)+4 : ℝ) * (79+2) * (2/3)^80) (by gcongr; norm_num)
      norm_num
  have he : v.ord.tau v.q 79 = v.ord.mass v.q 79 / (1 - v.ord.ratio v.q 79) := by
    unfold ord; split <;> rfl
  have htau : v.ord.tau v.q 79 ≤ (1/100000) / (1/4) := by rw [he]; gcongr
  have hv := val_bound hz (show v.q ≤ 17 / 20 by linarith)
  apply (add_le_add (mul_le_mul_of_nonneg_left htau (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))).trans
  apply le_trans (b := 2 * ((1/100000) / (1/4)) + 20 * ((2/3)^81 * 600)) (by gcongr)
  norm_num

theorem remainder_le (ht : divisor v.second * mass81 v.xs ≤ D^82) :
    remainder univ (v.ts h) 79 ≤ (budget v.second : ℝ) / 1000 := by
  have hd : (0 : ℝ) < divisor v.second := by unfold divisor; split <;> positivity
  have he : (divisor v.second : ℝ) * mass81 v.xs ≤ (D : ℝ)^82 := by exact_mod_cast ht
  have hb : 600 * (mass81 v.xs : ℝ) / D ^ 82 ≤ 600 / divisor v.second := by
    rw [div_le_div_iff₀ (pow_pos d_pos 82) hd]
    linarith only [he]
  have ha := (rows_bound v.xs (v.valid h)).trans hb
  simp only [remainder, ts, Fintype.sum_option, constTerms, target, SampleRow.term, sample,
    Complex.norm_real, Real.norm_of_nonneg v.q_nonneg] at ha ⊢
  apply le_trans (b := Real.exp 1 / 2 * (1 / 10000 + 600 / divisor v.second))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← add_assoc]
    exact add_le_add (v.special h) ha
  cases v.second <;> norm_num [divisor, budget] <;> linarith [Real.exp_one_lt_three]

omit h in
theorem sound {p : ℤ} (hc : v.verify p = true) {G : ℂ → ℂ} (hg : InBlochClass G) :
    (p : ℝ) / 1000 ≤ (v.t.point * v.ord.eval G v.q + v.n.point * deriv G v.q).re := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hv,ht⟩,hl,hm,hb⟩ := hc
  have hs := v.tests_sound hv 0 v.bs ht
  simp only [hl, Nat.zero_add] at hs
  have hr := v.remainder_le hv hm
  have he := v.base_eq hv
  have ha : ((p : ℝ) + budget v.second) * D^4 + 1000 * (v.bs.sum : ℝ) * D^3 ≤
      1000 * ((v.n.x : ℝ) * D^3 + offset v.xs) := by
    have hcast := (Int.cast_le (R := ℝ)).mpr hb
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] at hcast
    exact hcast
  have hh : (p : ℝ) / 1000 + (budget v.second : ℝ) / 1000 + (v.bs.sum : ℝ) / D ≤
      ((v.n.x : ℝ) * D^3 + offset v.xs) / D^4 := by
    norm_num [D] at ha ⊢
    linarith only [ha]
  have hratio : (v.target hv).d.ratio ‖(v.target hv).p‖ 79 < 1 := by
    simp only [target, Complex.norm_real, Real.norm_of_nonneg v.q_nonneg]
    exact (v.ratio hv).trans_lt (by norm_num)
  apply le_trans _ (constLower_le (rows v.xs (v.valid hv)) (v.target hv) v.n.point hg 79 hratio)
  change _ ≤ lower univ (v.ts hv) 79 - _
  unfold lower
  linarith only [hh,hs,hr,he]

end Choi.ExactDual.Dual
