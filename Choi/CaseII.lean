module

public import Choi.CaseI

/- Section 10. The two analytic estimates on critical points are explicit
   inputs. A lifted cyclic gap need not be the shorter angular distance. -/
@[expose] public section
noncomputable section
open C57a Real Set
namespace Choi

def TypeASeparation (G : ℂ → ℂ) : Prop :=
  ∀ z u : ℂ, z ≠ u → ‖z‖ ≤ R1 → ‖u‖ ≤ R1 → deriv G z = 0 → deriv G u = 0 →
    deltaA < separation z.arg u.arg

def gapFloor (b d : Bool) : ℝ := if b || d then delta₀ else deltaA

def CaseII (G : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ x ∈ contact (sheet G)ᶜ c, ∃ y ∈ contact (sheet G)ᶜ c, ∃ z ∈ contact (sheet G)ᶜ c,
    x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ) ∧
    ∃ (b d f : Bool) (l m r : ℝ), Nominal G x b l ∧ Nominal G y d m ∧ Nominal G z f r ∧
      l ≤ m ∧ m ≤ r ∧ r ≤ l + 2 * π ∧
      m - l ∈ Icc (gapFloor b d) (gapCap b d) ∧
      r - m ∈ Icc (gapFloor d f) (gapCap d f) ∧
      l + 2 * π - r ∈ Icc (gapFloor f b) (gapCap f b)

variable {G : ℂ → ℂ} {c x y z : ℂ} {b d f : Bool} {l m r : ℝ}

lemma Nominal.turn (h : Nominal G x b l) : Nominal G x b (l + 2 * π : ℝ) := by
  rw [turn_eq]; exact h

private lemma closing_cap (hnot : ¬ CaseI G c) (hdev : TypeADeviation G)
    (hx : x ∈ contact (sheet G)ᶜ c) (hy : y ∈ contact (sheet G)ᶜ c)
    (hz : z ∈ contact (sheet G)ᶜ c) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hh : (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ))
    (hn : ∀ w ∈ ({x,y,z} : Set ℂ), w ≠ 0)
    (hl : Nominal G x b l) (hm : Nominal G y d m) (hr : Nominal G z f r)
    (hlm : l ≤ m) (hmr : m ≤ r) (hrl : r ≤ l + 2 * π)
    (hc : l + 2 * π - r ≤ π + 2 * (11 * π / 360)) :
    l + 2 * π - r < gapCap f b := by
  have hp := noPair_of_notCaseI hnot hz hx hzx hr hl
  have hab : separation r l < alphaAB → l + 2 * π - r < alphaAB := by
    intro h
    rw [separation_comm] at h
    rcases le_total π (r-l) with ha | ha
    · rw [separation_wrap ha hrl] at h
      linarith only [h]
    · rw [separation_small (hlm.trans hmr) ha] at h
      unfold alphaAB ticks at h ⊢
      linarith only [h,hc,pi_pos]
  cases f <;> cases b
  · change l + 2 * π - r < delta₁
    unfold delta₁ ticks
    linarith only [hc,pi_pos]
  · exact hab (hp (.inr rfl))
  · exact hab (hp (.inl rfl))
  · have hspan := bb_span hh hn hlm hmr (hl.near (hn x (by simp)) hdev)
      (hm.near (hn y (by simp)) hdev) (hr.near (hn z (by simp)) hdev)
      (noPair_of_notCaseI hnot hx hy hxy hl hm) (noPair_of_notCaseI hnot hy hz hyz hm hr)
    have h := hp (.inl rfl)
    rw [separation_comm, separation_wrap hspan hrl] at h
    linarith only [h]

private lemma mixed_lower {g s t : ℝ} (hsum : g + s + t = 2 * π)
    (hg : g < gapCap b d) (hs : s < gapCap d f) (ht : t < gapCap f b)
    (hB : b = true ∨ d = true) : delta₀ < g := by
  have h₁ : t + g + s = 2 * π := by linarith
  have h₂ : s + t + g = 2 * π := by linarith
  cases b <;> cases d <;> cases f
  · simp at hB
  · simp at hB
  · exact (caseII_AAB h₁ ht hg hs).2.1
  · exact (caseII_ABB h₁ ht hg hs).2.1
  · exact (caseII_AAB h₂ hs ht hg).2.2
  · exact (caseII_ABB hsum hg hs ht).1
  · exact (caseII_ABB h₂ hs ht hg).2.2
  · exact (caseII_BBB hsum hg hs ht).1

private lemma gap_mem (haa : TypeASeparation G) (hxy : x ≠ y)
    (hl : Nominal G x b l) (hm : Nominal G y d m) (hlm : l ≤ m)
    {s t : ℝ} (hsum : m - l + s + t = 2 * π)
    (hg : m - l < gapCap b d) (hs : s < gapCap d f) (ht : t < gapCap f b) :
    m - l ∈ Icc (gapFloor b d) (gapCap b d) := by
  refine ⟨?_,hg.le⟩
  by_cases hB : b = true ∨ d = true
  · have he : (b || d) = true := by simpa using hB
    rw [gapFloor, ite_eq_left he]
    exact (mixed_lower hsum hg hs ht hB).le
  obtain ⟨rfl,rfl⟩ : b = false ∧ d = false := by simpa using hB
  obtain ⟨u,_,hu,hux,hdu,hu'⟩ := hl
  obtain ⟨v,_,hv,hvy,hdv,hv'⟩ := hm
  have huv : u ≠ v := fun h => hxy (hux.symm.trans ((congrArg G h).trans hvy))
  have h := haa u v huv hu hv hdu hdv
  rw [← hu', ← hv'] at h
  have hd := separation_lift l m
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlm)] at hd
  exact h.le.trans hd

/-- Each cyclic reordering presents one of the three gaps as the closing gap.
    The full turn is added to the lift, never to the underlying point. -/
theorem ordered_caseII (hnot : ¬ CaseI G c) (hdev : TypeADeviation G)
    (haa : TypeASeparation G)
    (hx : x ∈ contact (sheet G)ᶜ c) (hy : y ∈ contact (sheet G)ᶜ c)
    (hz : z ∈ contact (sheet G)ᶜ c) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hh : (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ))
    (hn : ∀ w ∈ ({x,y,z} : Set ℂ), w ≠ 0)
    (hl : Nominal G x b l) (hm : Nominal G y d m) (hr : Nominal G z f r)
    (hlm : l ≤ m) (hmr : m ≤ r) (hrl : r ≤ l + 2 * π) : CaseII G c := by
  refine ⟨x,hx,y,hy,z,hz,hxy,hyz,hzx,hh,b,d,f,l,m,r,hl,hm,hr,hlm,hmr,hrl,?_⟩
  obtain ⟨g₁,g₂,g₃⟩ := nominal_cyclic_gap_bounds hh hn
    (hl.uniform_near (hn x (by simp)) hdev) (hm.uniform_near (hn y (by simp)) hdev)
    (hr.uniform_near (hn z (by simp)) hdev) hlm hmr hrl
  have h₃ := closing_cap hnot hdev hx hy hz hxy hyz hzx hh hn hl hm hr hlm hmr hrl g₃
  rw [← rotate_triple x y z] at hh hn
  have hlm' := add_le_add_left hlm (2 * π)
  have h₁ : m - l < gapCap b d := by
    have h := closing_cap hnot hdev hy hz hx hyz hzx hxy hh hn hm hr hl.turn
      hmr hrl hlm' (by linarith only [g₁])
    linarith only [h]
  rw [← rotate_triple y z x] at hh hn
  have h₂ : r - m < gapCap d f := by
    have h := closing_cap hnot hdev hz hx hy hzx hxy hyz hh hn hr hl.turn hm.turn
      hrl hlm' (add_le_add_left hmr _) (by linarith only [g₂])
    linarith only [h]
  exact ⟨gap_mem haa hxy hl hm hlm (by ring) h₁ h₂ h₃,
    gap_mem haa hyz hm hr hmr (by ring) h₂ h₃ h₁,
    gap_mem haa hzx hr hl.turn hrl (by ring) h₃ h₁ h₂⟩

lemma lift_on_turn (a : Angle) (p : ℝ) :
    ∃ q ∈ Icc p (p + 2 * π), (q : Angle) = a := by
  let v := (a - p).toReal
  have he : ((v + p : ℝ) : Angle) = a := by
    rw [Angle.coe_add, show (v : Angle) = a - p from Angle.coe_toReal _, sub_add_cancel]
  obtain ⟨ha,hb⟩ : -π < v ∧ v ≤ π := Angle.toReal_mem_Ioc _
  rcases le_total 0 v with h | h
  · exact ⟨v + p, ⟨by linarith, by linarith [pi_pos]⟩, he⟩
  · exact ⟨v + p + 2 * π, ⟨by linarith [pi_pos], by linarith⟩, (turn_eq _).trans he⟩

theorem three_contact_caseII (hg : ClosedClass G) (bad : blochRadius G < ENNReal.ofReal rho)
    (hc : ExtremeCenter (sheet G)ᶜ c) (hnot : ¬ CaseI G c)
    (hdev : TypeADeviation G) (haa : TypeASeparation G)
    (hx : x ∈ contact (sheet G)ᶜ c) (hy : y ∈ contact (sheet G)ᶜ c)
    (hz : z ∈ contact (sheet G)ᶜ c) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hh : (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ)) : CaseII G c := by
  have ho := sheet_obstacle hg.1 bad
  have had := ho.admissible (hc.1 0)
  have hn : ∀ w ∈ ({x,y,z} : Set ℂ), w ≠ 0 := by
    intro w hw
    apply norm_pos_iff.mp
    apply ho.norm_pos
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx.1
    · exact hy.1
    · exact hz.1
  obtain ⟨b,a,ha⟩ := nominal_exists (classify hg.1 had hx)
  obtain ⟨d,t,ht⟩ := nominal_exists (classify hg.1 had hy)
  obtain ⟨f,u,hu⟩ := nominal_exists (classify hg.1 had hz)
  obtain ⟨m,⟨hm,hm'⟩,he⟩ := lift_on_turn t a.toReal
  obtain ⟨r,⟨hr,hr'⟩,he'⟩ := lift_on_turn u a.toReal
  have hl : Nominal G x b a.toReal := by rw [Angle.coe_toReal]; exact ha
  rw [← he] at ht
  rw [← he'] at hu
  rcases le_total m r with h | h
  · exact ordered_caseII hnot hdev haa hx hy hz hxy hyz hzx hh hn hl ht hu hm h hr'
  · have hswap : ({x,y,z} : Set ℂ) = {x,z,y} := by
      ext w
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    rw [hswap] at hh hn
    exact ordered_caseII hnot hdev haa hx hz hy hzx.symm hyz.symm hxy.symm hh hn
      hl hu ht hr h hm'

/-- Section 10, conditional on the deviation and separation estimates of Section 8. -/
theorem choose_caseI_or_caseII (hg : ClosedClass G) (bad : blochRadius G < ENNReal.ofReal rho)
    (hdev : TypeADeviation G) (haa : TypeASeparation G) :
    ∃ c, ExtremeCenter (sheet G)ᶜ c ∧ (CaseI G c ∨ CaseII G c) := by
  obtain ⟨c,hc,h⟩ := choose_caseI_or_triple hg bad hdev
  refine ⟨c,hc,or_iff_not_imp_left.mpr ?_⟩
  intro hnot
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hzx,hh⟩ := h.resolve_left hnot
  exact three_contact_caseII hg bad hc hnot hdev haa hx hy hz hxy hyz hzx hh

end Choi
