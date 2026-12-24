module

public import Choi.DevData

/- Integer tests for the fixed 59-term truncation. -/
@[expose] public section
namespace Choi.ExactDual

def checks (xs : List Row) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, b :: bs => check xs j b && checks xs (j+1) bs

def offset : List Row → ℤ
  | [] => 0
  | a :: xs => a.c.x - (a.w : ℤ) * D ^ 3 + offset xs

def base (xs : List Row) : ℤ := T.x * R * D ^ 2 + N.x * D ^ 3 + offset xs

def tailMass : List Row → ℕ
  | [] => 0
  | a :: xs => a.w * a.r ^ 61 + tailMass xs

theorem base_check : (5 : ℤ) * D ^ 4 ≤ 1000 * base samples := by decide +kernel
theorem sum_check : 1000 * budgets.sum ≤ 2 * D := by decide +kernel
theorem tail_check : 1000 * 750 * tailMass samples ≤ 2 * D ^ 62 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem residual_checks : checks samples 0 budgets = true := by decide +kernel

end Choi.ExactDual
