module

public import Choi.FirstHit

/- Quantitative Bonk disk and identification of its inverse with invSheet. -/
@[expose] public section
noncomputable section
open C57a Set Complex Metric Filter Topology
namespace Choi

def a₀ : ℝ := 1 / Real.sqrt 3
def b₀ : ℝ := Real.sqrt 3 / 4

lemma a_pos : 0 < a₀ := by unfold a₀; positivity
lemma b_pos : 0 < b₀ := by unfold b₀; positivity
lemma a_small : a₀ < R1 := by
  unfold a₀ R1
  rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
lemma a_lt_one : a₀ < 1 := a_small.trans (by unfold R1; norm_num)
lemma a_sq : a₀ ^ 2 = 1 / 3 := by
  rw [a₀, div_pow, Real.sq_sqrt (by norm_num), one_pow]

def primitive (s : ℝ) := s * (1 - 2*s*a₀) / (1-s*a₀)^2
def density (s : ℝ) := (1-Real.sqrt 3*s)/(1-s / Real.sqrt 3)^3

lemma primitive_deriv {s : ℝ} (hs : s ≤ a₀) : HasDerivAt primitive (density s) s := by
  have hd : 0 < 1 - s*a₀ := by nlinarith [mul_le_mul_of_nonneg_right hs a_pos.le, a_sq]
  have h1 := (hasDerivAt_id' s).mul_const a₀
  have h2 := ((hasDerivAt_id' s).const_mul 2).mul_const a₀
  have h := ((hasDerivAt_id' s).mul (h2.const_sub 1)).div ((h1.const_sub 1).pow 2)
    (pow_ne_zero 2 hd.ne')
  have ha : Real.sqrt 3 = 3*a₀ := by
    unfold a₀; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold primitive density
  rw [show s / Real.sqrt 3 = s*a₀ by unfold a₀; ring, ha]
  convert h using 1
  simp only [Pi.pow_apply, Pi.mul_apply]
  rw [div_eq_div_iff (pow_ne_zero 3 hd.ne') (pow_ne_zero 2 (pow_ne_zero 2 hd.ne'))]
  ring

lemma primitive_right : primitive a₀ = b₀ := by
  unfold primitive b₀
  rw [mul_assoc 2, ← sq, a_sq]
  unfold a₀
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

variable {G : ℂ → ℂ}

theorem sphere_bound (hg : InBlochClass G) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) a₀) :
    b₀ ≤ ‖G z‖ := by
  have hn := mem_sphere_zero_iff_norm.mp hz
  let u := z / Complex.ofReal a₀
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, hn, Complex.norm_real, Real.norm_of_nonneg a_pos.le, div_self a_pos.ne']
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have he : Complex.ofReal a₀ * u = z := by
    unfold u; field_simp [Complex.ofReal_ne_zero.mpr a_pos.ne']
  let f : ℝ → ℝ := fun s => (G (s*u) / u).re - primitive s
  let f' : ℝ → ℝ := fun s => (deriv G (s*u)).re - density s
  have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖(s : ℂ)*u‖ = s := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
  have hd (s : ℝ) (hs : s ∈ Icc 0 a₀) : HasDerivAt f (f' s) s := by
    have hm : (s : ℂ) * u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm s hs.1]; exact hs.2.trans_lt a_lt_one
    have hg' := (hg.1.analyticOnNhd isOpen_ball _ hm).differentiableAt.hasDerivAt
    have hl : HasDerivAt (fun x : ℂ => x*u) u (s : ℂ) := by simpa using (hasDerivAt_id (s : ℂ)).mul_const u
    have hh := (hg'.comp (s : ℂ) hl).div_const u
    rw [mul_div_cancel_right₀ _ hu'] at hh
    exact hh.real_of_complex.sub (primitive_deriv hs.2)
  have hmono : MonotoneOn f (Icc 0 a₀) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have hm : (s : ℂ)*u ∈ ball (0 : ℂ) a₀ := by rw [mem_ball_zero_iff, hnorm s hs.1.le]; exact hs.2
    have hh := bonk_lower hg hm
    rw [hnorm s hs.1.le] at hh
    exact sub_nonneg.mpr hh
  have hh := hmono (left_mem_Icc.mpr a_pos.le) (right_mem_Icc.mpr a_pos.le) a_pos.le
  have hzero : f 0 = 0 := by simp [f, primitive, hg.2.1]
  rw [hzero, show f a₀ = (G z / u).re - b₀ by simp only [f,he,primitive_right], sub_nonneg] at hh
  exact hh.trans ((Complex.re_le_norm _).trans (by rw [norm_div,hu,div_one]))

lemma bonk_image (hg : InBlochClass G) : SurjOn G (ball 0 a₀) (ball 0 b₀) := by
  refine ball_subset_image_ball_of_sphere_bound hg.1 a_pos a_lt_one ?_
    ⟨0,mem_ball_self a_pos,hg.2.1⟩ b_pos ?_
  · rintro ⟨w,hw⟩
    have he : G =ᶠ[𝓝 (0 : ℂ)] fun _ => w := eventually_of_mem (ball_mem_nhds _ a_pos) hw
    have h := he.deriv_eq
    simp [hg.2.2.1] at h
  · intro z hz; rw [sub_zero]; exact sphere_bound hg hz

theorem bonk_sheet (hg : InBlochClass G) :
    ball 0 b₀ ⊆ sheet G ∧ MapsTo (invSheet G) (ball 0 b₀) (ball 0 a₀) := by
  let h := Function.invFunOn G (ball 0 a₀)
  have hi : InjOn G (ball 0 a₀) := noshiro_warschawski_injOn hg
  have hh : MapsTo h (ball 0 b₀) (ball 0 a₀) := (bonk_image hg).mapsTo_invFunOn
  have he : ∀ w ∈ ball (0 : ℂ) b₀, G (h w) = w := fun _ hw => (bonk_image hg).rightInvOn_invFunOn hw
  have hsub : ball (0 : ℂ) a₀ ⊆ ball 0 1 := ball_subset_ball a_lt_one.le
  have ha : AnalyticOnNhd ℂ h (ball 0 b₀) := by
    intro w hw
    have hn : deriv G (h w) ≠ 0 := by
      intro hz
      have hp := bonk_re_deriv_pos hg (hh hw)
      simp [hz] at hp
    obtain ⟨r,hr,g,q,hg',_⟩ := local_branch hg (hsub (hh hw)) hn
    rw [he w hw] at q hg'
    have hq := q.analytic _ (mem_ball_self hr)
    apply hq.congr
    have hm : g w ∈ ball (0 : ℂ) a₀ := hg'.symm ▸ hh hw
    filter_upwards [hq.continuousAt (isOpen_ball.mem_nhds hm),ball_mem_nhds w hr,
      isOpen_ball.mem_nhds hw] with y hy hyr hyb
    exact hi hy (hh hyb) ((q.right _ hyr).trans (he _ hyb).symm)
  have h0 := mem_ball_self (x := (0 : ℂ)) b_pos
  have hp : Patch G (ball 0 b₀) h := ⟨⟨isOpen_ball,ha,fun _ hx => hsub (hh hx),he⟩,
    (convex_ball _ _).starConvex h0, h0, hi (hh h0) (mem_ball_self a_pos) ((he _ h0).trans hg.2.1.symm)⟩
  exact ⟨fun _ hw => ⟨_,_,hp,hw⟩,fun _ hw => by rw [hp.agree hg hw]; exact hh hw⟩

theorem origin_clear (hg : InBlochClass G) (bad : blochRadius G < ENNReal.ofReal rho) :
    b₀ ≤ infDist 0 (sheet G)ᶜ := by
  apply (le_infDist (sheet_obstacle hg bad).hasPoint).mpr
  intro w hw
  exact le_of_not_gt fun hn => hw ((bonk_sheet hg).1 (mem_ball'.mpr hn))

end Choi
