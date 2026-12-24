module

public import Choi.Angles

/- Section 10: bound the complementary gap of three ordered nominal lifts.
   In this module `true` denotes type B. All distances are in radians. -/
@[expose] public section
noncomputable section
open Real Set
namespace Choi

def ticks (n : ℝ) := n * (2 * π) / 262144

def deviation (b : Bool) : ℝ := if b then 0 else 11 * π / 360

def gapCap (b d : Bool) : ℝ :=
  if b && d then ticks 129000 else if b || d then ticks 119400 else ticks 139083

def noPair (b d : Bool) (a t : ℝ) : Prop :=
  b = true ∨ d = true → separation a t < gapCap b d

lemma lift_near {w : ℂ} {a e : ℝ} (h : separation w.arg a ≤ e) :
    ∃ u : ℝ, (u : Angle) = w.arg ∧ |u-a| ≤ e := by
  refine ⟨((w.arg : Angle) - a).toReal + a, ?_, ?_⟩
  · rw [Angle.coe_add, Angle.coe_toReal, sub_add_cancel]
  · rw [add_sub_cancel_right]; exact h

lemma separation_small {l r : ℝ} (h : l ≤ r) (hp : r-l ≤ π) :
    separation l r = r-l := by
  rw [separation_comm, separation, ← Angle.coe_sub]
  exact Angle.abs_toReal_coe_eq_self_iff.mpr ⟨sub_nonneg.mpr h,hp⟩

lemma separation_wrap {l r : ℝ} (hp : π ≤ r-l) (hu : r ≤ l + 2*π) :
    separation l r = 2*π - (r-l) := by
  have h := separation_small hu (show l + 2*π - r ≤ π by linarith)
  rw [Angle.coe_add, Angle.coe_two_pi, add_zero, separation_comm] at h
  linarith

private lemma triple_span {x y z : ℂ} (hh : (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ))
    (hn : ∀ w ∈ ({x,y,z} : Set ℂ), w ≠ 0) {l m r e : ℝ} (hl : l ≤ m) (hr : m ≤ r)
    (hx : separation x.arg l ≤ e) (hy : separation y.arg m ≤ e)
    (hz : separation z.arg r ≤ e) : π ≤ r-l + 2*e := by
  apply arc_span hh hn
  intro w hw
  simp only [mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨l,⟨le_rfl,hl.trans hr⟩,hx⟩
  · exact ⟨m,⟨hl,hr⟩,hy⟩
  · exact ⟨r,⟨hl.trans hr,le_rfl⟩,hz⟩

lemma rotate_triple (x y z : ℂ) : ({y,z,x} : Set ℂ) = {x,y,z} := by
  ext w
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

lemma turn_eq (a : ℝ) : ((a + 2 * π : ℝ) : Angle) = (a : Angle) := by
  rw [Angle.coe_add, Angle.coe_two_pi, add_zero]

/-- For three directions surrounding the origin, every cyclic nominal gap is
    at most a half turn plus twice the maximum angular deviation. -/
theorem nominal_cyclic_gap_bounds {x y z : ℂ}
    (hh : (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ))
    (hn : ∀ w ∈ ({x,y,z} : Set ℂ), w ≠ 0)
    {l m r e : ℝ} (hx : separation x.arg l ≤ e) (hy : separation y.arg m ≤ e)
    (hz : separation z.arg r ≤ e)
    (hlm : l ≤ m) (hmr : m ≤ r) (hrl : r ≤ l + 2 * π) :
    m - l ≤ π + 2 * e ∧ r - m ≤ π + 2 * e ∧
      l + 2 * π - r ≤ π + 2 * e := by
  have hx' : separation x.arg (l + 2 * π : ℝ) ≤ e := by rw [turn_eq]; exact hx
  have hy' : separation y.arg (m + 2 * π : ℝ) ≤ e := by rw [turn_eq]; exact hy
  have h₃ := triple_span hh hn hlm hmr hx hy hz
  rw [← rotate_triple x y z] at hh hn
  have h₁ := triple_span hh hn hmr hrl hy hz hx'
  rw [← rotate_triple y z x] at hh hn
  have h₂ := triple_span hh hn hrl (add_le_add_left hlm _) hz hx' hy'
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩

private lemma near_B {b : Bool} {l m : ℝ} (h : l ≤ m) (hp : m-l ≤ π)
    (hs : noPair true b l m) : m-l + deviation b < π := by
  have hk := hs (.inl rfl)
  rw [separation_small h hp] at hk
  cases b <;> norm_num [gapCap, ticks, deviation] at hk ⊢ <;> linarith [pi_pos]

/-- The third true direction may move past a type B endpoint. If the
    complementary gap is longer than pi, one of the two short-arc tests
    with the third nominal direction must already give a Case I pair. -/
theorem bb_span {x y z : ℂ} (hh : (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ))
    (hn : ∀ w ∈ ({x,y,z} : Set ℂ), w ≠ 0) {l m r : ℝ} {b : Bool}
    (hl : l ≤ m) (hr : m ≤ r) (hx : separation x.arg l ≤ 0)
    (hy : separation y.arg m ≤ deviation b) (hz : separation z.arg r ≤ 0)
    (hs : noPair true b l m) (ht : noPair b true m r) : π ≤ r-l := by
  by_contra! hp
  have h1 := near_B hl (by linarith) hs
  have h2 := near_B (b := b) hr (by linarith) (by
    intro _
    have h := ht (.inr rfl)
    cases b <;> exact h)
  obtain ⟨u,hu,hd⟩ := lift_near hy
  obtain ⟨ha,hb⟩ := abs_le.mp hd
  have hu' : separation y.arg u ≤ 0 := by rw [hu]; simp [separation]
  have hw : π ≤ max r u - min l u + 2*0 := by
    apply arc_span hh hn
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨l,⟨min_le_left _ _,(hl.trans hr).trans (le_max_left _ _)⟩,hx⟩
    · exact ⟨u,⟨min_le_right _ _,le_max_right _ _⟩,hu'⟩
    · exact ⟨r,⟨(min_le_left _ _).trans (hl.trans hr),le_max_left _ _⟩,hz⟩
  by_cases huL : u < l
  · rw [max_eq_left (le_trans huL.le (le_trans hl hr)), min_eq_right huL.le] at hw
    linarith
  · by_cases huR : r < u
    · rw [max_eq_right huR.le,
        min_eq_left (le_trans (le_trans hl hr) huR.le)] at hw
      linarith
    · rw [max_eq_left (le_of_not_gt huR), min_eq_left (le_of_not_gt huL)] at hw
      linarith

end Choi
