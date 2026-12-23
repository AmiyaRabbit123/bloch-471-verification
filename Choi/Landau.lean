module

public import Choi.Analysis

@[expose] public section
noncomputable section
open C57a Metric Set
namespace Choi

theorem below_radius {G : ℂ → ℂ} {R r : ℝ} (hR : 0 < R)
    (hg : ENNReal.ofReal R ≤ blochRadius G) (hr : r < R) : HasSchlichtDisk G r := by
  have h : ENNReal.ofReal r < blochRadius G :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hr) hg
  unfold blochRadius at h
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp h
  obtain ⟨⟨c, U, ho, hs, hi, hu⟩, hrt⟩ := lt_iSup_iff.mp ht
  have hle : r ≤ t := le_of_not_gt fun hn => hrt.not_ge (ENNReal.ofReal_le_ofReal hn.le)
  exact ⟨c, U, ho, hs, hi, (ball_subset_ball hle).trans hu⟩

/-- Choi, Lemma 2.1. The normalized radius is a supremum, not a maximum. -/
theorem landau {R : ℝ} (hR : 0 < R)
    (H : ∀ G : ℂ → ℂ, ClosedClass G → ENNReal.ofReal R ≤ blochRadius G) :
    R ≤ blochConst := by
  apply blochConst_ge_of_forall_hasSchlichtDisk hR.le
  intro F hf hf0 r hr
  exact landau_disk hR (fun G hg _ ht => below_radius hR (H G hg) ht) hf hf0 hr

/-- In particular a violation supplies a single normalized counterexample
    holomorphic past the whole closed unit disc. -/
theorem counterexample (bad : blochConst < 471 / 1000) :
    ∃ G : ℂ → ℂ, ClosedClass G ∧ blochRadius G < ENNReal.ofReal (471 / 1000) := by
  by_contra! h
  exact bad.not_ge (landau (by norm_num) h)

end Choi
