module

public import Choi.Gaps

/- Section 10: exact integer arithmetic for the Case II gap margins. -/
@[expose] public section
noncomputable section
open Real
namespace Choi

def delta₀ : ℝ := ticks 3640
def delta₁ : ℝ := ticks 139083
def alphaAB : ℝ := ticks 119400
def alphaBB : ℝ := ticks 129000

def deltaA : ℝ := ticks 29127

lemma alphaAB_lt_pi_sub_dev : alphaAB < π - 11 * π / 360 := by
  unfold alphaAB ticks
  nlinarith [pi_pos]

lemma alphaBB_lt_pi : alphaBB < π := by
  unfold alphaBB ticks
  nlinarith [pi_pos]

theorem two_point_AB {a b c : Angle} {e : ℝ}
    (hab : separation a b = π) (hnear : separation c a ≤ e)
    (he : e ≤ 11 * π / 360) : alphaAB ≤ separation c b := by
  have h := separation_lower_of_near hab hnear
  linarith [alphaAB_lt_pi_sub_dev]

theorem two_point_BB {a b : Angle} (hab : separation a b = π) :
    alphaBB ≤ separation a b := by
  linarith [alphaBB_lt_pi]

lemma lower_gap {g₁ g₂ g₃ u₁ u₂ : ℝ} (hsum : g₁ + g₂ + g₃ = 2 * π)
    (h₁ : g₁ < u₁) (h₂ : g₂ < u₂) : 2 * π - u₁ - u₂ < g₃ := by
  linarith

lemma margin_AAB : delta₀ < 2 * π - delta₁ - alphaAB := by
  unfold delta₀ delta₁ alphaAB ticks
  nlinarith [pi_pos]

lemma margin_ABB : delta₀ < 2 * π - alphaAB - alphaBB := by
  unfold delta₀ alphaAB alphaBB ticks
  nlinarith [pi_pos]

lemma margin_BB : delta₀ < 2 * π - 2 * alphaAB := by
  unfold delta₀ alphaAB ticks
  nlinarith [pi_pos]

lemma margin_BBB : delta₀ < 2 * π - 2 * alphaBB := by
  unfold delta₀ alphaBB ticks
  nlinarith [pi_pos]

theorem caseII_AAB {gAA gAB₁ gAB₂ : ℝ}
    (hsum : gAA + gAB₁ + gAB₂ = 2 * π)
    (haa : gAA < delta₁) (hab₁ : gAB₁ < alphaAB) (hab₂ : gAB₂ < alphaAB) :
    delta₀ < gAA ∧ delta₀ < gAB₁ ∧ delta₀ < gAB₂ := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : delta₀ < gAA
    · exact h
    · have hsum' : gAB₁ + gAB₂ + gAA = 2 * π := by linarith [hsum]
      linarith [margin_BB, lower_gap hsum' hab₁ hab₂]
  · have hsum' : gAA + gAB₂ + gAB₁ = 2 * π := by linarith [hsum]
    exact margin_AAB.trans (lower_gap hsum' haa hab₂)
  · exact margin_AAB.trans (lower_gap hsum haa hab₁)

theorem caseII_ABB {gAB₁ gAB₂ gBB : ℝ}
    (hsum : gAB₁ + gAB₂ + gBB = 2 * π)
    (hab₁ : gAB₁ < alphaAB) (hab₂ : gAB₂ < alphaAB) (hbb : gBB < alphaBB) :
    delta₀ < gAB₁ ∧ delta₀ < gAB₂ ∧ delta₀ < gBB := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum' : gAB₂ + gBB + gAB₁ = 2 * π := by linarith [hsum]
    exact margin_ABB.trans (lower_gap hsum' hab₂ hbb)
  · have hsum' : gAB₁ + gBB + gAB₂ = 2 * π := by linarith [hsum]
    exact margin_ABB.trans (lower_gap hsum' hab₁ hbb)
  · have hgap : 2 * π - 2 * alphaAB < gBB := by
      linarith [lower_gap hsum hab₁ hab₂]
    exact margin_BB.trans hgap

theorem caseII_BBB {g₁ g₂ g₃ : ℝ}
    (hsum : g₁ + g₂ + g₃ = 2 * π)
    (h₁ : g₁ < alphaBB) (h₂ : g₂ < alphaBB) (h₃ : g₃ < alphaBB) :
    delta₀ < g₁ ∧ delta₀ < g₂ ∧ delta₀ < g₃ := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum' : g₂ + g₃ + g₁ = 2 * π := by linarith [hsum]
    have hgap : 2 * π - 2 * alphaBB < g₁ := by
      linarith [lower_gap hsum' h₂ h₃]
    exact margin_BBB.trans hgap
  · have hsum' : g₁ + g₃ + g₂ = 2 * π := by linarith [hsum]
    have hgap : 2 * π - 2 * alphaBB < g₂ := by
      linarith [lower_gap hsum' h₁ h₃]
    exact margin_BBB.trans hgap
  · have hgap : 2 * π - 2 * alphaBB < g₃ := by
      linarith [lower_gap hsum h₁ h₂]
    exact margin_BBB.trans hgap

end Choi
