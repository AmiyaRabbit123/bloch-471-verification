module

public import Choi.Deviation
public import Choi.Leaf

/- Sections 7-8. Exact interpretation of the constant certificates.
   The multiplier of the derivative equality can be any complex number. -/
@[expose] public section
noncomputable section
open C57a Metric Finset
namespace Choi

structure SampleRow where
  z : ℂ
  u : ℂ
  κ : ℝ
  inside : z ∈ ball (0 : ℂ) 1
  direction : ‖u‖ ≤ 1
  nonneg : 0 ≤ κ

def SampleRow.term (r : SampleRow) := sample r.z r.u r.κ r.inside

variable {ι : Type} (rows : ι → SampleRow) (t : Term) (ν : ℂ)

def constTerms : Option (Option ι) → Term
  | none => t
  | some none => ⟨.val, t.p, ν, t.inside⟩
  | some (some i) => (rows i).term

variable [Fintype ι]

def constLower (L : ℕ) : ℝ := lower univ (constTerms rows t ν) L - ∑ i, (rows i).κ

/-- The `constLB` objective includes the constant offset from every sample.
    Only the distinguished term can need a nontrivial tail ratio check. -/
theorem constLower_le {G : ℂ → ℂ} (hg : InBlochClass G) (L : ℕ)
    (hr : t.d.ratio ‖t.p‖ L < 1) :
    constLower rows t ν L ≤ (t.c * t.d.eval G t.p + ν * deriv G t.p).re := by
  have hratio : ∀ i ∈ univ, (constTerms rows t ν i).d.ratio ‖(constTerms rows t ν i).p‖ L < 1 := by
    rintro (_ | (_ | i)) _
    · exact hr
    · exact mem_ball_zero_iff.mp t.inside
    · exact mem_ball_zero_iff.mp (rows i).inside
  have bound := certificate_explicit univ (constTerms rows t ν) hg L hratio
  have hs : ∑ i, ((rows i).term.c * deriv G (rows i).z).re ≤ ∑ i, (rows i).κ := by
    apply sum_le_sum
    intro i _
    exact sub_nonpos.mp (sample_nonpos hg (rows i).inside (rows i).direction (rows i).nonneg)
  simp only [linear, Fintype.sum_option, constTerms, SampleRow.term, sample, Order.eval,
    Complex.add_re, Complex.re_sum] at bound
  simp only [SampleRow.term, sample] at hs
  unfold constLower
  simp only [Complex.add_re, Order.eval]
  linarith only [bound,hs]

def devTerm : Term := ⟨.prim, R1, devCoeff, by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (a_pos.trans a_small).le]
  norm_num [R1]⟩

/-- The remaining premise is an inequality on finite data, not a hypothesis
    about analytic functions. It still needs a kernel-checked numerical proof. -/
theorem typeADeviation_of_constLower {G : ℂ → ℂ} (hg : InBlochClass G) (L : ℕ)
    (h : 0 ≤ constLower rows devTerm ν L) : TypeADeviation G := by
  apply typeADeviation_of_devA hg
  intro H hH hd
  have hbound := constLower_le rows devTerm ν hH L (mem_ball_zero_iff.mp devTerm.inside)
  have he : 0 ≤ (devCoeff * H R1 + ν * deriv H R1).re := h.trans hbound
  simpa [hd] using he

end Choi
