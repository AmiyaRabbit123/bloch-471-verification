module

public import Choi.CaseArithmetic

/- Section 10. A nominal angle is tied to the very same critical preimage
   that will be used in the type-A box. Type B uses the image direction. -/
@[expose] public section
noncomputable section
open C57a Set Real
namespace Choi

def TypeADeviation (G : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ R1 → deriv G z = 0 → |(G z/z).arg| ≤ 11 * π / 360

def Nominal (G : ℂ → ℂ) (w : ℂ) (b : Bool) (a : Angle) : Prop :=
  if b then caseB G w ∧ a = w.arg else
    ∃ z : ℂ, a₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R1 ∧ G z = w ∧ deriv G z = 0 ∧ a = z.arg

variable {G : ℂ → ℂ} {c x y : ℂ}

def CaseI (G : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ x ∈ contact (sheet G)ᶜ c, ∃ y ∈ contact (sheet G)ᶜ c, x ≠ y ∧
    ∃ (b d : Bool) (a t : Angle), Nominal G x b a ∧ Nominal G y d t ∧
      (b = true ∨ d = true) ∧ separation a t ∈ Icc (gapCap b d) π

lemma nominal_exists (h : caseA G x ∨ caseB G x) : ∃ b a, Nominal G x b a := by
  rcases h with ⟨z,hz,hr,he,hd⟩ | hb
  · exact ⟨false,z.arg,z,hz,hr,he,hd,rfl⟩
  · exact ⟨true,x.arg,hb,rfl⟩

lemma Nominal.near {b : Bool} {a : Angle} (h : Nominal G x b a)
    (hx : x ≠ 0) (hdev : TypeADeviation G) : separation x.arg a ≤ deviation b := by
  cases b
  · obtain ⟨z,hz,hr,he,hd,rfl⟩ := h
    rw [separation_arg hx (norm_pos_iff.mp (a_pos.trans_le hz)), ← he]
    exact hdev z hr hd
  · obtain ⟨_,rfl⟩ := h
    simp [deviation,separation]

lemma Nominal.uniform_near {b : Bool} {a : Angle} (h : Nominal G x b a)
    (hx : x ≠ 0) (hdev : TypeADeviation G) : separation x.arg a ≤ 11 * π / 360 := by
  apply (h.near hx hdev).trans
  cases b
  · exact le_rfl
  · change (0 : ℝ) ≤ 11 * π / 360
    positivity

theorem noPair_of_notCaseI (hnot : ¬ CaseI G c)
    (hx : x ∈ contact (sheet G)ᶜ c) (hy : y ∈ contact (sheet G)ᶜ c)
    (hne : x ≠ y) {b d : Bool} {l r : ℝ}
    (hl : Nominal G x b l) (hr : Nominal G y d r) : noPair b d l r := by
  intro hB
  exact lt_of_not_ge fun h => hnot
    ⟨x,hx,y,hy,hne,b,d,l,r,hl,hr,hB,h,separation_le_pi _ _⟩

private theorem caseI_with_B (hx : x ∈ contact (sheet G)ᶜ c)
    (hy : y ∈ contact (sheet G)ᶜ c) (hne : x ≠ y) (hx0 : x ≠ 0)
    (ht : caseA G x ∨ caseB G x) (hb : caseB G y)
    (hop : separation x.arg y.arg = π) (hdev : TypeADeviation G) : CaseI G c := by
  refine ⟨x,hx,y,hy,hne,?_⟩
  rcases ht with ha | ha
  · obtain ⟨z,hz,hr,he,hd,hn⟩ := caseA_nominal_bound ha hx0 hdev
    rw [separation_comm] at hn
    exact ⟨false,true,z.arg,y.arg,⟨z,hz,hr,he,hd,rfl⟩,⟨hb,rfl⟩,.inr rfl,
      two_point_AB hop hn le_rfl,separation_le_pi _ _⟩
  · exact ⟨true,true,x.arg,y.arg,⟨ha,rfl⟩,⟨hb,rfl⟩,.inr rfl,
      two_point_BB hop,separation_le_pi _ _⟩

theorem two_contact_caseI (hg : ClosedClass G) (bad : blochRadius G < ENNReal.ofReal rho)
    (hc : ExtremeCenter (sheet G)ᶜ c) (hne : x ≠ y)
    (hp : contact (sheet G)ᶜ c = {x,y}) (hdev : TypeADeviation G) : CaseI G c := by
  have ho := sheet_obstacle hg.1 bad
  have had := ho.admissible (hc.1 0)
  have hx : x ∈ contact (sheet G)ᶜ c := by rw [hp]; simp
  have hy : y ∈ contact (sheet G)ᶜ c := by rw [hp]; simp
  have hop := ho.antipodal_angle hc.1 hp
  rcases (two_contacts hg bad hc hp).2 with hb | hb
  · rw [separation_comm] at hop
    exact caseI_with_B hy hx hne.symm (norm_pos_iff.mp (ho.norm_pos hy.1))
      (classify hg.1 had hy) hb hop hdev
  · exact caseI_with_B hx hy hne (norm_pos_iff.mp (ho.norm_pos hx.1))
      (classify hg.1 had hx) hb hop hdev

theorem choose_caseI_or_triple (hg : ClosedClass G)
    (bad : blochRadius G < ENNReal.ofReal rho) (hdev : TypeADeviation G) :
    ∃ c, ExtremeCenter (sheet G)ᶜ c ∧
      (CaseI G c ∨ ∃ x ∈ contact (sheet G)ᶜ c, ∃ y ∈ contact (sheet G)ᶜ c,
        ∃ z ∈ contact (sheet G)ᶜ c, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
          (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ)) := by
  obtain ⟨c,hc,h⟩ := choose_case hg bad
  refine ⟨c,hc,h.imp_left ?_⟩
  rintro ⟨x,y,hxy,hp,_⟩
  exact two_contact_caseI hg bad hc hxy hp hdev

end Choi
