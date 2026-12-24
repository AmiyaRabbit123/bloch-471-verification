module

public import Choi.DevTail

/- Choi, Section 8. Integer checks for first and second derivatives of f = G'.
   P.Zeng with OpenAI Codex, CC BY-NC-SA 4.0. -/
@[expose] public section
namespace Choi.ExactDual

structure Dual where
  second : Bool
  s : ℕ
  t : Pair
  n : Pair
  xs : List Row
  bs : List ℕ

def mass81 : List Row → ℕ
  | [] => 0
  | a :: xs => a.w * a.r ^ 81 + mass81 xs

namespace Dual
variable (v : Dual)

def num (j : ℕ) : Pair :=
  let m : ℕ := if v.second then (j+2) * (j+1) * D^5 * v.s^j else (j+2) * D^4 * v.s^(j+1)
  (v.t.scale m).add ((v.n.scale (↑(D^3 * v.s^(j+2) : ℕ))).add (moments (j+2) v.xs))

def test (j b : ℕ) : Bool :=
  decide (aNum j * (v.num j).sq * D^2 ≤ aDen j * (D^(j+6))^2 * b^2)

def tests : ℕ → List ℕ → Bool
  | _, [] => true
  | j, b :: bs => v.test j b && tests (j+1) bs

def budget (second : Bool) : ℕ := if second then 200 else 5
def divisor (second : Bool) : ℕ := if second then 5000 else 250000

def good : Bool := v.xs.all Row.valid && decide
  (3 * v.s ≤ 2 * D ∧ v.t.sq ≤ (2*D)^2 ∧ v.n.sq ≤ (20*D)^2)

def verify (p : ℤ) : Bool := v.good && v.tests 0 v.bs && decide
  (v.bs.length = 79 ∧ divisor v.second * mass81 v.xs ≤ D^82 ∧
   (p + budget v.second) * D^4 + 1000 * (v.bs.sum : ℤ) * D^3 ≤
     1000 * (v.n.x * D^3 + offset v.xs))

end Dual
end Choi.ExactDual
