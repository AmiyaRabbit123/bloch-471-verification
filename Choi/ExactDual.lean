module

public import Choi.RationalCone

/- Integer arithmetic for Choi's Section 8 dual, P.Zeng with OpenAI Codex.
   CC BY-NC-SA 4.0. No rounding is performed when taking complex powers. -/
@[expose] public section
namespace Choi.ExactDual

def D : ℕ := 131072000
def R : ℕ := 86507500

structure Pair where
  x : ℤ
  y : ℤ

def T : Pair := ⟨18874368, 197656576⟩
def N : Pair := ⟨8231715, -26116283⟩

def Pair.add (p q : Pair) : Pair := ⟨p.x + q.x, p.y + q.y⟩
def Pair.scale (p : Pair) (a : ℤ) : Pair := ⟨a * p.x, a * p.y⟩
def Pair.mul (p q : Pair) : Pair := ⟨p.x * q.x - p.y * q.y, p.x * q.y + p.y * q.x⟩
def Pair.sq (p : Pair) : ℕ := p.x.natAbs ^ 2 + p.y.natAbs ^ 2

def Pair.pow (p : Pair) : ℕ → Pair
  | 0 => ⟨1, 0⟩
  | k+1 => (p.pow k).mul p

structure Row where
  z : Pair
  u : Pair
  w : ℕ
  r : ℕ

def Row.valid (a : Row) : Bool :=
  decide (a.z.sq ≤ a.r ^ 2 ∧ 20 * a.r ≤ 17 * D ∧ a.u.sq ≤ D ^ 2)

def Row.c (a : Row) : Pair := a.u.scale (a.w * ((D : ℤ) ^ 2 - a.z.sq))

def moments (k : ℕ) : List Row → Pair
  | [] => ⟨0, 0⟩
  | a :: xs => (a.c.mul (a.z.pow k)).add (moments k xs)

def numerator (xs : List Row) (j : ℕ) : Pair :=
  (T.scale (↑(D ^ 2 * R ^ (j+3) : ℕ))).add
    (((N.scale (↑(D ^ 3 * R ^ (j+2) : ℕ))).add (moments (j+2) xs)).scale (↑(j+3 : ℕ)))

def denominator (j : ℕ) : ℕ := (j+3) * D ^ (j+6)
def aNum (j : ℕ) : ℕ := if j = 0 then 1 else (j+2+2) ^ (j+2+2)
def aDen (j : ℕ) : ℕ := if j = 0 then 1 else 4 * (j+2) ^ (j+2)

def check (xs : List Row) (j b : ℕ) : Bool :=
  decide (aNum j * (numerator xs j).sq * D ^ 2 ≤ aDen j * denominator j ^ 2 * b ^ 2)

noncomputable section
open Metric Finset

def Pair.val (p : Pair) : ℂ := ⟨p.x, p.y⟩
def Pair.point (p : Pair) : ℂ := p.val / D

lemma d_pos : 0 < (D : ℝ) := by norm_num [D]
lemma d_ne : (D : ℂ) ≠ 0 := by norm_num [D]

lemma Pair.val_add (p q : Pair) : (p.add q).val = p.val + q.val := by
  apply Complex.ext <;> simp [val, add]

lemma Pair.val_mul (p q : Pair) : (p.mul q).val = p.val * q.val := by
  apply Complex.ext <;> simp [val, mul]

lemma Pair.val_scale (p : Pair) (a : ℤ) : (p.scale a).val = a * p.val := by
  apply Complex.ext <;> simp [val, scale]

lemma Pair.val_pow (p : Pair) (k : ℕ) : (p.pow k).val = p.val ^ k := by
  induction k with
  | zero => apply Complex.ext <;> simp [pow, val]
  | succ k ih => rw [pow, val_mul, ih, pow_succ]

lemma Pair.norm_sq (p : Pair) : ‖p.val‖ ^ 2 = (p.sq : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [val, sq, sq_abs]
  ring

lemma Pair.bound (p : Pair) {r : ℕ} (h : p.sq ≤ r ^ 2) : ‖p.point‖ ≤ (r : ℝ) / D := by
  rw [point, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ d_pos.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq]
  exact_mod_cast h

lemma Row.radius (a : Row) (ha : a.valid = true) : (a.r : ℝ) / D ≤ 17 / 20 := by
  have h := (of_decide_eq_true ha).2.1
  rw [div_le_div_iff₀ d_pos (by norm_num), mul_comm]
  exact_mod_cast h

lemma Row.norm_z (a : Row) (ha : a.valid = true) : ‖a.z.point‖ ≤ (a.r : ℝ) / D :=
  a.z.bound (of_decide_eq_true ha).1

def Row.sampleRow (a : Row) (ha : a.valid = true) : SampleRow :=
  ⟨a.z.point, a.u.point, (a.w : ℝ) / D,
    mem_ball_zero_iff.mpr ((a.norm_z ha).trans_lt ((a.radius ha).trans_lt (by norm_num))),
    by simpa [div_self d_pos.ne'] using a.u.bound (r := D) (of_decide_eq_true ha).2.2,
    by positivity⟩

theorem Row.coeff (a : Row) (ha : a.valid = true) :
    (a.sampleRow ha).term.c = a.c.val / (D : ℂ) ^ 4 := by
  simp only [sampleRow, SampleRow.term, sample, Pair.point, norm_div, Complex.norm_natCast,
    div_pow, Pair.norm_sq, c, Pair.val_scale]
  push_cast
  norm_num [D]
  ring

def rows (xs : List Row) (h : xs.all Row.valid = true) (i : Fin xs.length) : SampleRow :=
  (xs.get i).sampleRow (List.all_eq_true.mp h _ (List.get_mem _ _))

lemma a_squared (j : ℕ) : A j ^ 2 = (aNum j : ℝ) / aDen j := by
  by_cases h : j = 0
  · simp [A, aNum, aDen, h]
  simp only [A, aNum, aDen, ite_eq_right h, Real.sq_sqrt (by positivity :
    0 ≤ (((j+2 : ℕ) : ℝ)+2) ^ (j+2+2) / (4 * ((j+2 : ℕ) : ℝ) ^ (j+2)))]
  push_cast
  rfl

theorem check_sound (xs : List Row) (j b : ℕ) (h : check xs j b = true) :
    A j * ‖(numerator xs j).val / (denominator j : ℂ)‖ ≤ (b : ℝ) / D := by
  have hd : (0 : ℝ) < aDen j := by unfold aDen; split <;> positivity
  have he : (0 : ℝ) < denominator j := by unfold denominator D; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, a_squared, norm_div, Complex.norm_natCast, div_pow, Pair.norm_sq,
    div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (pow_pos d_pos 2),
    mul_comm ((b : ℝ)^2)]
  unfold check at h
  exact_mod_cast of_decide_eq_true h

end
end Choi.ExactDual
