module

public import Choi.Series

/- Explicit tails in Choi, Section 7. The potential argument works on every
   finite prefix and therefore also for a possibly zero evaluation point. -/
@[expose] public section
noncomputable section
open C57a Complex Metric Finset
namespace Choi

def Order.ratio (d : Order) (q : ℝ) (L : ℕ) : ℝ :=
  match d with
  | .first => q * ((L : ℝ)+3) * (L+5) / (((L : ℝ)+2) * (L+4))
  | .second => q * ((L : ℝ)+3) * (L+5) / (((L : ℝ)+1) * (L+4))
  | _ => q

def Order.mass (d : Order) (q : ℝ) (j : ℕ) : ℝ :=
  match d with
  | .prim => ((j : ℝ)+4) * q^(j+3) / ((j : ℝ)+3)
  | .val => ((j : ℝ)+4) * q^(j+2)
  | .first => ((j : ℝ)+4) * (j+2) * q^(j+1)
  | .second => ((j : ℝ)+4) * (j+2) * (j+1) * q^j

def Order.potential (d : Order) (q : ℝ) (L j : ℕ) : ℝ :=
  match d with
  | .val => q^(j+2) * (((j : ℝ)+4) / (1-q) + q / (1-q)^2)
  | _ => d.mass q j / (1 - d.ratio q L)

def Order.tau (d : Order) (q : ℝ) (L : ℕ) : ℝ := d.potential q L L

lemma norm_shift (j n : ℕ) : ‖(j : ℂ) + n‖ = (j : ℝ) + n := by
  simpa using Complex.norm_natCast (j+n)

lemma mass_eq (d : Order) (p : ℂ) (j : ℕ) :
    ((j : ℝ)+4) * ‖d.kernel p j‖ = d.mass ‖p‖ j := by
  have h1 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by simpa using norm_shift j 1
  have h2 : ‖(j : ℂ) + 2‖ = (j : ℝ) + 2 := by simpa using norm_shift j 2
  have h3 : ‖(j : ℂ) + 3‖ = (j : ℝ) + 3 := by simpa using norm_shift j 3
  cases d <;> simp [Order.kernel, Order.mass, norm_pow, h1, h2, h3] <;> ring

private lemma ratio_step (d : Order) (q : ℝ) (hq : 0 ≤ q) (L m : ℕ) (hd : d ≠ .val) :
    d.mass q (m+L+1) ≤ d.ratio q L * d.mass q (m+L) := by
  cases d with
  | val => contradiction
  | prim =>
    simp only [Order.mass, Order.ratio, Nat.cast_add, Nat.cast_one]
    rw [show m+L+1+3 = m+L+3+1 by omega, pow_succ]
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  | first =>
    simp only [Order.mass, Order.ratio, Nat.cast_add, Nat.cast_one]
    rw [pow_succ q (m+L+1)]
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  | second =>
    simp only [Order.mass, Order.ratio, Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity

lemma potential_step (d : Order) (q : ℝ) (hq : 0 ≤ q) (L m : ℕ)
    (hr : d.ratio q L < 1) :
    d.mass q (m+L) + d.potential q L (m+L+1) ≤ d.potential q L (m+L) := by
  by_cases h : d = .val
  · subst d
    change q < 1 at hr
    apply le_of_eq
    simp only [Order.mass, Order.potential, Nat.cast_add, Nat.cast_one]
    rw [show m+L+1+2 = m+L+2+1 by omega, pow_succ]
    field_simp [sub_pos.mpr hr]
    ring
  · have hs := ratio_step d q hq L m h
    have e (j : ℕ) : d.potential q L j = d.mass q j / (1-d.ratio q L) := by
      cases d <;> first | rfl | contradiction
    rw [e, e, ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ (sub_pos.mpr hr)]
    linarith

theorem kernel_tail (d : Order) (p : ℂ) (L m : ℕ) (hr : d.ratio ‖p‖ L < 1) :
    ∑ j ∈ range m, (((j+L : ℕ) : ℝ)+4) * ‖d.kernel p (j+L)‖ ≤ d.tau ‖p‖ L := by
  simp_rw [mass_eq]
  have hp : 0 ≤ d.potential ‖p‖ L (m+L) := by
    have h := sub_pos.mpr hr
    cases d <;> simp only [Order.potential, Order.mass] at * <;>
      first | positivity | (change 0 < 1 - ‖p‖ at h; positivity)
  suffices h : ∑ j ∈ range m, d.mass ‖p‖ (j+L) + d.potential ‖p‖ L (m+L) ≤ d.tau ‖p‖ L by
    linarith
  clear hp
  induction m with
  | zero => simp [Order.tau]
  | succ m ih =>
    rw [sum_range_succ, Nat.succ_add, Nat.succ_eq_add_one, add_assoc]
    exact le_trans (add_le_add_right (potential_step d ‖p‖ (norm_nonneg _) L m hr) _) ih

variable {ι : Type} (s : Finset ι) (t : ι → Term)

def remainder (L : ℕ) : ℝ := (Real.exp 1 / 2) *
  ∑ i ∈ s, ‖(t i).c‖ * (t i).d.tau ‖(t i).p‖ L

theorem explicit_tail (L m : ℕ) (hr : ∀ i ∈ s, (t i).d.ratio ‖(t i).p‖ L < 1) :
    ∑ j ∈ range m, weight (j+L) * ‖residual s t (j+L)‖ ≤ remainder s t L := by
  unfold weight residual remainder
  simp_rw [mul_assoc (Real.exp 1 / 2), ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j ∈ range m, ∑ i ∈ s, ‖(t i).c‖ *
        ((((j+L : ℕ) : ℝ)+4) * ‖(t i).d.kernel (t i).p (j+L)‖) := by
      apply sum_le_sum
      intro j _
      apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
      rw [Finset.mul_sum]
      apply le_of_eq
      exact sum_congr rfl fun i _ => by rw [norm_mul]; ring
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (kernel_tail _ _ L m (hr i hi)) (norm_nonneg _)

def lower (L : ℕ) : ℝ := (constant s t).re -
  (∑ j ∈ range L, A j * ‖residual s t j‖) - remainder s t L

theorem certificate_explicit {G : ℂ → ℂ} (hg : InBlochClass G) (L : ℕ)
    (hr : ∀ i ∈ s, (t i).d.ratio ‖(t i).p‖ L < 1) :
    lower s t L ≤ (linear s t G).re :=
  certificate s t hg L _ (fun m => explicit_tail s t L m hr)

end Choi
