module

public import Choi.Analysis

/- Choi, Section 7. P.Zeng, with OpenAI Codex. CC BY-NC-SA 4.0.
   Index j represents k = j + 2, avoiding negative exponents throughout. -/
@[expose] public section
noncomputable section
open C57a Complex Metric Finset
namespace Choi

inductive Order where
  | prim | val | first | second
  deriving DecidableEq

def Order.eval (d : Order) (G : ℂ → ℂ) (p : ℂ) : ℂ :=
  match d with
  | .prim => G p
  | .val => deriv G p
  | .first => deriv (deriv G) p
  | .second => deriv (deriv (deriv G)) p

def Order.base (d : Order) (p : ℂ) : ℂ :=
  match d with
  | .prim => p
  | .val => 1
  | _ => 0

def Order.kernel (d : Order) (p : ℂ) (j : ℕ) : ℂ :=
  match d with
  | .prim => p ^ (j + 3) / ((j : ℂ) + 3)
  | .val => p ^ (j + 2)
  | .first => ((j : ℂ) + 2) * p ^ (j + 1)
  | .second => ((j : ℂ) + 2) * (j + 1) * p ^ j

def a (G : ℂ → ℂ) (j : ℕ) := taylorCoeff (deriv G) (j + 2)

lemma coeff_succ (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (deriv f) n = taylorCoeff f (n+1) * ((n : ℂ) + 1) := by
  simp only [taylorCoeff, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have h : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem expansion {G : ℂ → ℂ} (hG : InBlochClass G) (d : Order) {p : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1) :
    HasSum (fun j => a G j * d.kernel p j) (d.eval G p - d.base p) := by
  have hf := deriv_differentiableOn hG
  cases d with
  | prim =>
    have h := (hasSum_nat_add_iff' 2).mpr (bloch_prim_taylor_sum hG hp)
    simp [sum_range_succ, bloch_coeff_zero hG, bloch_coeff_one hG] at h
    convert h using 1
    funext j
    simp only [a, Order.kernel]
    ring_nf
    rfl
  | val =>
    have h := (hasSum_nat_add_iff' 2).mpr (bloch_taylor_sum hf hp)
    simpa [a, Order.eval, Order.base, Order.kernel, sum_range_succ, bloch_coeff_zero hG,
      bloch_coeff_one hG] using h
  | first =>
    have h := (hasSum_nat_add_iff' 1).mpr (bloch_taylor_sum (hf.deriv isOpen_ball) hp)
    simp only [sum_range_one, coeff_succ (deriv G), Nat.cast_zero, zero_add, zero_mul,
      bloch_coeff_one hG, sub_zero] at h
    simp only [Order.eval, Order.base, sub_zero]
    convert h using 1
    funext j
    simp only [a, Order.kernel, Nat.cast_succ]
    ring
  | second =>
    have h := bloch_taylor_sum ((hf.deriv isOpen_ball).deriv isOpen_ball) hp
    simp only [Order.eval, Order.base, sub_zero]
    convert h using 1
    funext j
    simp only [a, Order.kernel, coeff_succ, Nat.cast_succ]
    ring

structure Term where
  d : Order
  p : ℂ
  c : ℂ
  inside : p ∈ ball (0 : ℂ) 1

variable {ι : Type} (s : Finset ι) (t : ι → Term)

def residual (j : ℕ) : ℂ := ∑ i ∈ s, (t i).c * (t i).d.kernel (t i).p j

def linear (G : ℂ → ℂ) : ℂ := ∑ i ∈ s, (t i).c * (t i).d.eval G (t i).p

def constant : ℂ := ∑ i ∈ s, (t i).c * (t i).d.base (t i).p

theorem combined {G : ℂ → ℂ} (hg : InBlochClass G) :
    HasSum (fun j => a G j * residual s t j) (linear s t G - constant s t) := by
  have h := hasSum_sum (s := s) fun i _ =>
    (expansion hg (t i).d (t i).inside).mul_left (t i).c
  simp only [mul_sub, sum_sub_distrib] at h
  convert h using 1
  funext j
  rw [residual, Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rfl

/-- Algebraic form of Choi's B_k for k >= 3, with the sharper A_2. -/
def A (j : ℕ) : ℝ :=
  if j = 0 then 1 else Real.sqrt (((j+2 : ℕ) + 2 : ℝ) ^ (j+2+2) /
    (4 * ((j+2 : ℕ) : ℝ) ^ (j+2)))

theorem coeff_bound {G : ℂ → ℂ} (hg : InBlochClass G) (j : ℕ) : ‖a G j‖ ≤ A j := by
  unfold A a
  split
  · subst j; exact bloch_coeff_two_norm_le_one hg
  · apply Real.le_sqrt_of_sq_le
    exact (le_div_iff₀ (by positivity)).mpr (bloch_coeff_cauchy_sq hg (k := j+2) (by omega))

def weight (j : ℕ) : ℝ := Real.exp 1 / 2 * (j + 4)

theorem coeff_coarse {G : ℂ → ℂ} (hg : InBlochClass G) (j : ℕ) : ‖a G j‖ ≤ weight j := by
  have h := bloch_coeff_exp_bound hg (k := j+2) (by omega)
  unfold weight a
  push_cast at h
  convert h using 2
  ring

/-- Choi's Lemma 7.1. L = K-1. The tail hypothesis is uniform in the
    length m of the finite partial sum, not an assumption of convergence. -/
theorem certificate {G : ℂ → ℂ} (hg : InBlochClass G) (L : ℕ) (T : ℝ)
    (tail : ∀ m : ℕ, ∑ j ∈ range m, weight (j+L) * ‖residual s t (j+L)‖ ≤ T) :
    (constant s t).re - (∑ j ∈ range L, A j * ‖residual s t j‖) - T ≤ (linear s t G).re := by
  let u := fun j => a G j * residual s t j
  let v := linear s t G - constant s t
  have h : HasSum u v := combined s t hg
  have hb : ‖v - ∑ j ∈ range L, u j‖ ≤ T := by
    apply le_of_tendsto ((hasSum_nat_add_iff' L).mpr h).tendsto_sum_nat.norm
    exact Filter.Eventually.of_forall fun m => le_trans (norm_sum_le_of_le _ fun j _ => by
      dsimp only [u]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (coeff_coarse hg _) (norm_nonneg _)) (tail m)
  have hc : ‖∑ j ∈ range L, u j‖ ≤ ∑ j ∈ range L, A j * ‖residual s t j‖ := by
    apply norm_sum_le_of_le
    intro j _
    dsimp only [u]; rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (coeff_bound hg _) (norm_nonneg _)
  have hd := norm_le_norm_sub_add v (∑ j ∈ range L, u j)
  have he := Complex.abs_re_le_norm v
  have hmin := (abs_le.mp he).1
  change -‖v‖ ≤ (linear s t G - constant s t).re at hmin
  rw [Complex.sub_re] at hmin
  linarith

end Choi
