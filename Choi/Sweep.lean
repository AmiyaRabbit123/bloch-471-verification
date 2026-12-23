module

public import Choi.TwoContacts

/- Planar contact selection. Sweep a supporting direction along a half-turn
   from -i*x to i*x through -x. Compactness gives a direction witnessing
   contacts on both sides of the line through x, unless x has an antipode. -/
@[expose] public section
noncomputable section
open Set Complex
namespace Choi

def turn (x y : ℂ) : ℝ := x.re*y.im - x.im*y.re

lemma turn_swap (x y : ℂ) : turn y x = -turn x y := by unfold turn; ring
lemma turn_self (x : ℂ) : turn x x = 0 := by unfold turn; ring

lemma turn_identity (x y z : ℂ) :
    ‖x‖^2 * turn y z = dot y x * turn x z - dot z x * turn x y := by
  simp only [turn, dot, Complex.sq_norm, Complex.normSq_apply]; ring

lemma dot_projection (x y : ℂ) :
    ‖x‖^2 • y = dot y x • x + turn x y • (x * I) := by
  apply Complex.ext <;> simp only [dot, turn, Complex.sq_norm, Complex.normSq_apply, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    add_re, add_im, I_re, I_im] <;> ring

lemma turn_cycle (x y z : ℂ) :
    turn y z • x + turn z x • y + turn x y • z = 0 := by
  apply Complex.ext <;> simp only [turn, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, add_re, add_im, zero_re, zero_im] <;> ring

private def times (A : Set ℂ) (p q : ℂ → ℝ) :=
  {t ∈ Icc (-1 : ℝ) 1 | ∃ w ∈ A, 0 ≤ q w ∧ (0 ≤ t ∨ p w ≤ 0) ∧
    (1 - t^2) * p w ≤ t * q w}

private lemma times_closed {A : Set ℂ} (ha : IsCompact A) {p q : ℂ → ℝ}
    (hp : Continuous p) (hq : Continuous q) : IsClosed (times A p q) := by
  let D := {r : ℝ × ℂ | 0 ≤ q r.2} ∩
    ({r : ℝ × ℂ | 0 ≤ r.1} ∪ {r : ℝ × ℂ | p r.2 ≤ 0}) ∩
    {r : ℝ × ℂ | (1 - r.1^2) * p r.2 ≤ r.1 * q r.2}
  have hd : IsClosed D := by
    refine ((isClosed_le continuous_const (hq.comp continuous_snd)).inter
      ((isClosed_le continuous_const continuous_fst).union
        (isClosed_le (hp.comp continuous_snd) continuous_const))).inter ?_
    exact isClosed_le (by fun_prop) (by fun_prop)
  have he : times A p q = Prod.fst '' ((Icc (-1 : ℝ) 1 ×ˢ A) ∩ D) := by
    ext t
    constructor
    · rintro ⟨ht,w,hw,hq',hs,hle⟩
      exact ⟨(t,w), ⟨⟨ht,hw⟩,⟨hq',hs⟩,hle⟩,rfl⟩
    · rintro ⟨⟨u,w⟩, ⟨⟨hu,hw⟩,⟨hq',hs⟩,hle⟩,rfl⟩
      exact ⟨hu,w,hw,hq',hs,hle⟩
  rw [he]
  exact (((isCompact_Icc.prod ha).inter_right hd).image continuous_fst).isClosed

private lemma times_left {A : Set ℂ} {p q : ℂ → ℝ}
    (hn : ∀ w ∈ A, q w = 0 → 0 < p w) : (-1 : ℝ) ∉ times A p q := by
  rintro ⟨_,w,hw,hq,hs,hle⟩
  norm_num at hs hle
  exact (hn w hw (le_antisymm hle hq)).not_ge hs

private theorem sweep {A : Set ℂ} (ha : IsCompact A) {p q : ℂ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hn : ∀ w ∈ A, q w = 0 → 0 < p w)
    (hd : ∀ t : ℝ, ∃ w ∈ A, (1 - t^2) * p w ≤ t * q w) :
    ∃ y ∈ A, ∃ z ∈ A, 0 < q y ∧ q z < 0 ∧ p z * q y ≤ p y * q z := by
  let L := times A p q
  let R := (fun t : ℝ => -t) ⁻¹' times A p (fun w => -q w)
  have hL : IsClosed L := times_closed ha hp hq
  have hR : IsClosed R := (times_closed ha hp hq.neg).preimage continuous_neg
  have hl : -1 ∉ L := times_left hn
  have hr : 1 ∉ R := times_left (fun w hw he => hn w hw (neg_eq_zero.mp he))
  have hcover : Icc (-1 : ℝ) 1 ⊆ L ∪ R := by
    intro t ht
    obtain ⟨w,hw,hw'⟩ := hd t
    have left (hq' : 0 ≤ q w) (hs : 0 ≤ t ∨ p w ≤ 0) : t ∈ L :=
      ⟨ht,w,hw,hq',hs,hw'⟩
    have right (hq' : q w ≤ 0) (hs : t ≤ 0 ∨ p w ≤ 0) : t ∈ R := by
      refine ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,w,hw,neg_nonneg.mpr hq',
        hs.imp_left neg_nonneg.mpr, ?_⟩
      simpa only [neg_sq, neg_mul_neg] using hw'
    rcases le_or_gt (p w) 0 with h | h
    · exact (le_total 0 (q w)).imp (fun hq' => left hq' (.inr h)) (fun hq' => right hq' (.inr h))
    have hs : 0 ≤ 1 - t^2 := by nlinarith [ht.1,ht.2]
    rcases mul_nonneg_iff.mp ((mul_nonneg hs h.le).trans hw') with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact .inl (left h2 (.inl h1))
    · exact .inr (right h2 (.inl h1))
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨t,ht,htL,htR⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc L R hL hR hcover
    ⟨1,hp1,(hcover hp1).resolve_right hr⟩ ⟨-1,hm,(hcover hm).resolve_left hl⟩
  have h1 : -1 < t := lt_of_le_of_ne ht.1 fun e => hl (e.symm ▸ htL)
  have h2 : t < 1 := lt_of_le_of_ne ht.2 fun e => hr (e ▸ htR)
  have hs : 0 < 1 - t^2 := by nlinarith
  obtain ⟨_,y,hy,hyq,_,hy'⟩ := htL
  obtain ⟨_,z,hz,hzq,_,hz'⟩ := htR
  simp only [neg_sq,neg_mul_neg,neg_nonneg] at hz' hzq
  have hqy : 0 < q y := by
    refine lt_of_le_of_ne hyq fun he => ?_
    exact (mul_pos hs (hn y hy he.symm)).not_ge (by simpa [← he] using hy')
  have hqz : q z < 0 := by
    refine lt_of_le_of_ne hzq fun he => ?_
    exact (mul_pos hs (hn z hz he)).not_ge (by simpa [he] using hz')
  refine ⟨y,hy,z,hz,hqy,hqz,(mul_le_mul_iff_right₀ hs).mp ?_⟩
  calc
    _ = (1 - t^2) * p z * q y := by ring
    _ ≤ t * q z * q y := mul_le_mul_of_nonneg_right hz' hqy.le
    _ = t * q y * q z := by ring
    _ ≤ (1 - t^2) * p y * q z := mul_le_mul_of_nonpos_right hy' hqz.le
    _ = _ := by ring

variable {S : Set ℂ} {c x : ℂ}

theorem Obstacle.sweep_contacts (h : Obstacle S) (hc : c ∈ centers S) (hx : x ∈ contact S c) :
    (∃ y ∈ contact S c, turn x y = 0 ∧ dot y x ≤ 0) ∨
    (∃ y ∈ contact S c, ∃ z ∈ contact S c, 0 < turn x y ∧ 0 ≤ turn y z ∧ 0 < turn z x) := by
  by_cases he : ∃ y ∈ contact S c, turn x y = 0 ∧ dot y x ≤ 0
  · exact .inl he
  right
  push Not at he
  have hd (t : ℝ) : ∃ w ∈ contact S c, (1 - t^2) * dot w x ≤ t * turn x w := by
    obtain ⟨w,hw,hw'⟩ := h.contact_direction hc (t • (x * I) + (-(1-t^2)) • x)
    rw [dot_symm, dot_combo, dot_symm x w, show dot (x * I) w = turn x w by simp [dot, turn]; ring] at hw'
    exact ⟨w,hw,by linarith⟩
  obtain ⟨y,hy,z,hz,hy',hz',hd'⟩ := sweep (compact_contact h.closed c)
    (p := fun w => dot w x) (q := turn x) (by unfold dot; fun_prop) (by unfold turn; fun_prop) he hd
  refine ⟨y,hy,z,hz,hy',?_,by rw [turn_swap x z]; exact neg_pos.mpr hz'⟩
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (h.norm_pos hx.1))
  rw [turn_identity]
  exact sub_nonneg.mpr hd'

/-- The planar contact alternative supplies nonnegative coefficients whose
    weighted sum vanishes. -/
theorem Obstacle.contact_barycentric (h : Obstacle S) (hc : c ∈ centers S)
    (hx : x ∈ contact S c) :
    (∃ y ∈ contact S c, x ≠ y ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ a • x + b • y = 0) ∨
    (∃ y ∈ contact S c, ∃ z ∈ contact S c, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ ∃ a b d : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 < a+b+d ∧ a • x + b • y + d • z = 0) := by
  rcases h.sweep_contacts hc hx with ⟨y,hy,hxy,hproj⟩ | ⟨y,hy,z,hz,hxy,hyz,hzx⟩
  · refine Or.inl ⟨y,hy,?_, -dot y x,‖x‖^2,neg_nonneg.mpr hproj,sq_nonneg _,?_,?_⟩
    · rintro rfl
      rw [dot_self] at hproj
      exact (sq_pos_of_pos (h.norm_pos hx.1)).not_ge hproj
    · exact add_pos_of_nonneg_of_pos (neg_nonneg.mpr hproj) (sq_pos_of_pos (h.norm_pos hx.1))
    · have hp := dot_projection x y
      rw [hxy, zero_smul, add_zero] at hp
      rw [hp, neg_smul, neg_add_cancel]
  · refine Or.inr ⟨y,hy,z,hz,?_,?_,?_,turn y z,turn z x,turn x y,hyz,hzx.le,hxy.le,
      by linarith, turn_cycle x y z⟩
    · rintro rfl; simp [turn_self] at hxy
    · rintro rfl; rw [turn_swap x y] at hzx; linarith
    · rintro rfl; simp [turn_self] at hzx

lemma zero_mem_convexHull_pair {A : Set ℂ} {x y : ℂ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b)
    (hzero : a • x + b • y = 0) (hx : x ∈ A) (hy : y ∈ A) :
    (0 : ℂ) ∈ convexHull ℝ A := by
  obtain ⟨u,hu,he⟩ := (convex_convexHull ℝ A).exists_mem_add_smul_eq
    (subset_convexHull ℝ A hx) (subset_convexHull ℝ A hy) ha hb
  have hu0 := (smul_eq_zero.mp (he.trans hzero)).resolve_left hs.ne'
  exact hu0 ▸ hu

lemma zero_mem_convexHull_triple {A : Set ℂ} {x y z : ℂ}
    {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : 0 < a+b+d)
    (hzero : a • x + b • y + d • z = 0) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    (0 : ℂ) ∈ convexHull ℝ A := by
  have cv := convex_convexHull ℝ A
  obtain ⟨u,hu,he⟩ := cv.exists_mem_add_smul_eq (subset_convexHull ℝ A hx)
    (subset_convexHull ℝ A hy) ha hb
  obtain ⟨v,hv,hv'⟩ := cv.exists_mem_add_smul_eq hu (subset_convexHull ℝ A hz) (add_nonneg ha hb) hd
  rw [he, hzero] at hv'
  exact ((smul_eq_zero.mp hv').resolve_left hs.ne') ▸ hv

/-- The segment alternative can be padded with *any* third contact. The
    origin may lie on an edge, so the conclusion uses the closed hull. -/
theorem Obstacle.select_contacts (h : Obstacle S) (hc : c ∈ centers S) :
    (∃ x y, x ≠ y ∧ contact S c = {x,y} ∧ (0 : ℂ) ∈ convexHull ℝ ({x,y} : Set ℂ)) ∨
    (∃ x ∈ contact S c, ∃ y ∈ contact S c, ∃ z ∈ contact S c,
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ (0 : ℂ) ∈ convexHull ℝ ({x,y,z} : Set ℂ)) := by
  obtain ⟨x,hx,he⟩ := h.closed.exists_infDist_eq_dist h.hasPoint c
  have hx' : x ∈ contact S c := ⟨hx,he⟩
  rcases h.contact_barycentric hc hx' with
    ⟨y,hy,hxy,a,b,ha,hb,hs,hzero⟩ |
    ⟨y,hy,z,hz,hxy,hyz,hzx,a,b,d,ha,hb,hd,hs,hzero⟩
  · have hp : (0 : ℂ) ∈ convexHull ℝ ({x,y} : Set ℂ) :=
      zero_mem_convexHull_pair ha hb hs hzero (by simp) (by simp)
    by_cases hall : contact S c ⊆ {x,y}
    · exact .inl ⟨x,y,hxy,Subset.antisymm hall (pair_subset hx' hy),hp⟩
    obtain ⟨z,hz,hn⟩ := not_subset.mp hall
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact .inr ⟨x,hx',y,hy,z,hz,hxy,(fun e => hn.2 e.symm),hn.1,
      convexHull_mono (pair_subset (by simp) (by simp)) hp⟩
  · exact .inr ⟨x,hx',y,hy,z,hz,hxy,hyz,hzx,
      zero_mem_convexHull_triple ha hb hd hs hzero (by simp) (by simp) (by simp)⟩

theorem Obstacle.contact_convexHull (h : Obstacle S) (hc : c ∈ centers S) :
    (0 : ℂ) ∈ convexHull ℝ (contact S c) := by
  rcases h.select_contacts hc with ⟨x,y,_,he,hp⟩ | ⟨x,hx,y,hy,z,hz,_,_,_,hp⟩
  · rwa [he]
  · exact convexHull_mono (insert_subset hx (pair_subset hy hz)) hp

theorem exists_nonpos_dot_of_mem_convexHull {A : Set ℂ}
    (h : (0 : ℂ) ∈ convexHull ℝ A) (v : ℂ) : ∃ x ∈ A, dot x v ≤ 0 := by
  have cv : Convex ℝ {x : ℂ | 0 < dot x v} := by
    intro x hx y hy a b ha hb hab
    change 0 < dot x v at hx
    change 0 < dot y v at hy
    change 0 < dot (a • x + b • y) v
    rw [dot_combo]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, zero_mul, zero_add]
      calc
        b * dot y v = 1 * dot y v := by rw [hb1]
        _ = dot y v := one_mul _
        _ > 0 := hy
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  by_contra! hn
  have hs : A ⊆ {x : ℂ | 0 < dot x v} := fun x hx => hn x hx
  have hz : 0 < dot (0 : ℂ) v := convexHull_min hs cv h
  simp [dot] at hz

theorem Obstacle.contact_nonpos_projection (h : Obstacle S) (hc : c ∈ centers S) (v : ℂ) :
    ∃ x ∈ contact S c, dot x v ≤ 0 :=
  exists_nonpos_dot_of_mem_convexHull (h.contact_convexHull hc) v

end Choi
