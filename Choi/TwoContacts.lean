module

public import Choi.Isolation

/- A locally constant contact set would leave a whole segment of maximizing
   centers in any direction orthogonal to all of its points. -/
@[expose] public section
noncomputable section
open C57a Metric Set Complex Filter Topology
namespace Choi

variable {S : Set ℂ} {c x y : ℂ}

lemma dot_self (x : ℂ) : dot x x = ‖x‖^2 := by
  simp [dot, Complex.sq_norm, Complex.normSq_apply]

lemma dot_symm (x y : ℂ) : dot x y = dot y x := by unfold dot; ring

lemma dot_neg (x y : ℂ) : dot x (-y) = -dot x y := by
  simp only [dot, neg_re, neg_im]; ring

lemma dot_combo (a b : ℝ) (x y z : ℂ) :
    dot (a • x + b • y) z = a * dot x z + b * dot y z := by
  simp only [dot, add_re, add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma Obstacle.norm_pos (h : Obstacle S) (hx : x ∈ S) : 0 < ‖x‖ := by
  simpa using h.clear.trans_le (infDist_le_dist_of_mem hx)

theorem Obstacle.other_contact (h : Obstacle S) (hc : c ∈ centers S) (hx : x ∈ contact S c) :
    ∃ y ∈ contact S c, y ≠ x := by
  obtain ⟨y, hy, hd⟩ := h.contact_direction hc (-x)
  refine ⟨y,hy,?_⟩
  rintro rfl
  rw [dot_neg, dot_self] at hd
  linarith [sq_pos_of_pos (h.norm_pos hx.1)]

/-- Opposite rays, with the lengths kept explicit for the angular reduction. -/
theorem Obstacle.antipodal (h : Obstacle S) (hc : c ∈ centers S)
    (hp : contact S c = {x,y}) : ‖y‖ • x + ‖x‖ • y = 0 := by
  have hx : x ∈ contact S c := by rw [hp]; simp
  have hy : y ∈ contact S c := by rw [hp]; simp
  have hx0 := h.norm_pos hx.1
  have hy0 := h.norm_pos hy.1
  let v := ‖y‖ • x + ‖x‖ • y
  let d := ‖x‖ * ‖y‖ + dot x y
  have h1 : dot x v = ‖x‖ * d := by
    unfold v d; rw [dot_symm, dot_combo, dot_self, dot_symm y x]; ring
  have h2 : dot y v = ‖y‖ * d := by
    unfold v d; rw [dot_symm, dot_combo, dot_self]; ring
  obtain ⟨w, hw, hdir⟩ := h.contact_direction hc (-v)
  rw [dot_neg] at hdir
  rw [hp, mem_insert_iff, mem_singleton_iff] at hw
  have hd : d ≤ 0 := by
    by_contra! hd
    rcases hw with rfl | rfl
    · linarith [mul_pos hx0 hd]
    · linarith [mul_pos hy0 hd]
  have hneg : dot v v ≤ 0 := by
    rw [show dot v v = ‖y‖ * dot x v + ‖x‖ * dot y v from dot_combo _ _ _ _ _, h1, h2]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hy0.le (mul_nonpos_of_nonneg_of_nonpos hx0.le hd))
      (mul_nonpos_of_nonneg_of_nonpos hx0.le (mul_nonpos_of_nonneg_of_nonpos hy0.le hd))
  rw [dot_self] at hneg
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v] : ‖v‖ = 0)

/-- If every contact is isolated among visible obstacles, nearby admissible
    centers have no new contacts. Compactness is only needed inside radius 2 rho. -/
theorem Obstacle.stable_contacts (h : Obstacle S) (hc : c ∈ centers S)
    (hi : ∀ w ∈ contact S c, ∀ᶠ y in 𝓝 w, visible S y → y = w) :
    ∀ᶠ d in 𝓝 c, contact S d ⊆ contact S c := by
  let U := interior {y : ℂ | visible S y → y ∈ contact S c}
  have hu : contact S c ⊆ U := by
    intro w hw
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hi w hw] with y hy
    exact fun hv => (hy hv).symm ▸ hw
  let K := (closedBall (0 : ℂ) (2 * rho) ∩ S) ∩ Uᶜ
  have hk : IsClosed K := (isClosed_closedBall.inter h.closed).inter isOpen_interior.isClosed_compl
  have sep : ∀ᶠ d in 𝓝 c, ∀ y ∈ K, infDist d S < dist d y := by
    by_cases hne : K.Nonempty
    · obtain ⟨z,hz,he⟩ := hk.exists_infDist_eq_dist hne c
      have hlt : infDist c S < infDist c K := by
        rw [he]
        exact lt_of_le_of_ne (infDist_le_dist_of_mem hz.1.2) (fun e => hz.2 (hu ⟨hz.1.2,e⟩))
      filter_upwards [(isOpen_lt (continuous_infDist_pt S) (continuous_infDist_pt K)).mem_nhds hlt]
        with d hd y hy
      exact lt_of_lt_of_le hd (infDist_le_dist_of_mem hy)
    · exact .of_forall fun _ y hy => (hne ⟨y,hy⟩).elim
  have ha : ‖c‖ < infDist c S := h.admissible (hc 0)
  filter_upwards [sep, (isOpen_lt continuous_norm (continuous_infDist_pt S)).mem_nhds ha]
    with d hd had y hy
  have hsmall := h.small d had
  have hbound : y ∈ closedBall (0 : ℂ) (2 * rho) := by
    have ht := dist_triangle (0 : ℂ) d y
    rw [dist_zero_left, dist_zero_left, ← hy.2] at ht
    change ‖d‖ < infDist d S at had
    exact mem_closedBall_zero_iff.mpr (by linarith)
  have hyu : y ∈ U := by
    by_contra hn
    exact (hd y ⟨⟨hbound,hy.1⟩,hn⟩).ne hy.2
  exact interior_subset hyu ⟨d,had,hy⟩

def ExtremeCenter (S : Set ℂ) (c : ℂ) : Prop :=
  c ∈ centers S ∧ ∀ v : ℂ, c+v ∈ centers S → c-v ∈ centers S → v = 0

theorem Obstacle.no_flat_direction (h : Obstacle S) (hc : ExtremeCenter S c)
    (hi : ∀ w ∈ contact S c, ∀ᶠ y in 𝓝 w, visible S y → y = w)
    (v : ℂ) (hv : ∀ w ∈ contact S c, dot w v = 0) : v = 0 := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), c + t • v ∈ centers S := by
    have ht : Tendsto (fun t : ℝ => c + t • v) (𝓝 0) (𝓝 c) := by
      have ht' : Continuous (fun t : ℝ => c + t • v) := by fun_prop
      simpa only [zero_smul, add_zero] using ht'.tendsto 0
    filter_upwards [ht.eventually (h.stable_contacts hc.1 hi)] with t ht'
    obtain ⟨w,hw,hd⟩ := h.closed.exists_infDist_eq_dist h.hasPoint (c + t • v)
    have hw' : w ∈ contact S (c + t • v) := ⟨hw,hd⟩
    have h0 := hv w (ht' hw')
    have hdot : dot w (c + t • v) = dot w c := by
      rw [dot_symm, ← one_smul ℝ c, dot_combo, one_smul, one_mul, dot_symm v w, h0,
        mul_zero, add_zero, dot_symm]
    intro z
    refine (hc.1 z).trans ?_
    rw [contact_power (ht' hw'), contact_power hw', hdot]
  have he' := (continuous_neg.tendsto (0 : ℝ))
  rw [neg_zero] at he'
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hp, hn⟩ := (hright.and
    ((he.and (he'.eventually he)).filter_mono nhdsWithin_le_nhds)).exists
  change c + (-t) • v ∈ centers S at hn
  rw [neg_smul, ← sub_eq_add_neg] at hn
  exact (smul_eq_zero.mp (hc.2 _ hp hn)).resolve_left ht.ne'

/-- Choi's two-point exclusion in the form needed in Section 10. The argument
    uses the bounded lift itself, not an arbitrary critical preimage of a value. -/
theorem two_contacts {G : ℂ → ℂ} (hg : ClosedClass G) (bad : blochRadius G < ENNReal.ofReal rho)
    (hc : ExtremeCenter (sheet G)ᶜ c) (hp : contact (sheet G)ᶜ c = {x,y}) :
    ‖y‖ • x + ‖x‖ • y = 0 ∧ (caseB G x ∨ caseB G y) := by
  have h := sheet_obstacle hg.1 bad
  have ha := h.antipodal hc.1 hp
  refine ⟨ha, ?_⟩
  by_contra! hn
  have hx : x ∈ contact (sheet G)ᶜ c := by rw [hp]; simp
  have hx0 := h.norm_pos hx.1
  have hi : ∀ w ∈ contact (sheet G)ᶜ c, ∀ᶠ z in 𝓝 w, visible (sheet G)ᶜ z → z = w := by
    intro w hw
    apply isolated_of_not_caseB hg (h.admissible (hc.1 0)) hw
    rw [hp, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hn.1
    · exact hn.2
  have hperp : dot x (x * I) = 0 := by simp [dot]; ring
  have hyperp : dot y (x * I) = 0 := by
    have he := congrArg (fun u => dot u (x * I)) ha
    rw [dot_combo, hperp, mul_zero, zero_add, show dot 0 (x * I) = 0 by simp [dot]] at he
    exact (mul_eq_zero.mp he).resolve_left hx0.ne'
  apply (mul_ne_zero (norm_pos_iff.mp hx0) I_ne_zero)
  apply h.no_flat_direction hc hi
  rw [hp]
  simp [hperp, hyperp]

end Choi
