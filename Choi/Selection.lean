module

public import Choi.TwoContacts
public import Choi.Sweep

/- The Section 4 alternatives consumed by the angular case analysis. -/
@[expose] public section
noncomputable section
open C57a Set
namespace Choi

theorem choose_case {G : ℂ → ℂ} (hg : ClosedClass G)
    (bad : blochRadius G < ENNReal.ofReal rho) :
    ∃ c, ExtremeCenter (sheet G)ᶜ c ∧
      ((∃ x y, x ≠ y ∧ contact (sheet G)ᶜ c = {x,y} ∧ (caseB G x ∨ caseB G y)) ∨
       ∃ x ∈ contact (sheet G)ᶜ c, ∃ y ∈ contact (sheet G)ᶜ c,
         ∃ z ∈ contact (sheet G)ᶜ c, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
           (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ)) := by
  have ho := sheet_obstacle hg.1 bad
  obtain ⟨c,hc,he⟩ := ho.exists_extreme
  have hce : ExtremeCenter (sheet G)ᶜ c := ⟨hc,he⟩
  rcases ho.select_contacts hc with ⟨x,y,hxy,hp,_⟩ |
    ⟨x,hx,y,hy,z,hz,hxy,hyz,hzx,hp⟩
  · exact ⟨c,hce,Or.inl ⟨x,y,hxy,hp,(two_contacts hg bad hce hp).2⟩⟩
  · exact ⟨c,hce,Or.inr ⟨x,hx,y,hy,z,hz,hxy,hyz,hzx,hp⟩⟩

end Choi
