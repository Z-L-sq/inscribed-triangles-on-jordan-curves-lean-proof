import Tri.Cusp

/-!
For each prescribed non-real triangle parameter, two points can be exceptional.
The determinant gives an obstruction independent of which vertex is at a tip
and of the choice of orientation.
-/

noncomputable section
open Set Complex

namespace Tri

private theorem area_bound (t u v : ℂ) (hv : v = t * u) {ε M : ℝ}
    (he : 0 < ε) (huM : ‖u‖ ≤ M) (hvM : ‖v‖ ≤ M)
    (hui : |u.im| ≤ 2 * ε * M) (hvi : |v.im| ≤ 2 * ε * M) :
    |t.im| * ‖u‖ ^ 2 ≤ 4 * ε * M ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg u).trans huM
  have hdet : t.im * ‖u‖ ^ 2 = v.im * u.re - v.re * u.im := by
    rw [hv, Complex.sq_norm, normSq_apply, mul_im, mul_re]
    ring
  calc
    |t.im| * ‖u‖ ^ 2 = |t.im * ‖u‖ ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
    _ = |v.im * u.re - v.re * u.im| := by rw [hdet]
    _ ≤ |v.im * u.re| + |v.re * u.im| := abs_sub _ _
    _ ≤ (2 * ε * M) * M + M * (2 * ε * M) := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul hvi ((abs_re_le_norm _).trans huM) (abs_nonneg _) (by positivity))
        (mul_le_mul ((abs_re_le_norm _).trans hvM) hui (abs_nonneg _) hM)
    _ = _ := by ring

private theorem no_hit_cone (S P : Set ℂ) (t : ℂ) (ε : ℝ) (he : 0 < ε)
    (hsmall : 4 * ε * (1 + ‖t‖)^2 < |t.im|)
    (hcone : ∀ p ∈ P, ∀ x ∈ S, |(x - p).im| ≤ ε * ‖x - p‖) :
    ¬ Hit S P (1-t) t (-1) := by
  rintro ⟨x,hx,y,hy,z,hz,hp,hd,hf⟩
  have hz' : z - x = t * (y - x) := by
    unfold F at hf
    linear_combination -hf
  have hu : 0 < ‖y - x‖ := by
    apply norm_pos_iff.mpr
    intro h
    rw [h, mul_zero] at hz'
    exact hd ⟨(sub_eq_zero.mp h).symm, (sub_eq_zero.mp h).trans (sub_eq_zero.mp hz').symm⟩
  let M := (1 + ‖t‖) * ‖y - x‖
  have hM : M = ‖y - x‖ + ‖z - x‖ := by
    rw [hz', norm_mul]
    unfold M
    ring
  have huM : ‖y - x‖ ≤ M := by rw [hM]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hvM : ‖z - x‖ ≤ M := by rw [hM]; exact le_add_of_nonneg_left (norm_nonneg _)
  have hwM : ‖y - z‖ ≤ M := by
    rw [hM, show y - z = (y - x) - (z - x) by ring]
    exact norm_sub_le _ _
  have h0 : (0 : ℝ) ≤ M := (norm_nonneg _).trans huM
  obtain ⟨p,hp,hxp,hyp,hzp⟩ :
      ∃ p ∈ P, ‖x - p‖ ≤ M ∧ ‖y - p‖ ≤ M ∧ ‖z - p‖ ≤ M := by
    rcases hp with hp | hp | hp
    · exact ⟨x,hp,by simpa using h0,huM,hvM⟩
    · exact ⟨y,hp,by rwa [norm_sub_rev],by simpa using h0,by rwa [norm_sub_rev]⟩
    · exact ⟨z,hp,by rwa [norm_sub_rev],hwM,by simpa using h0⟩
  have him (a : ℂ) (ha : a ∈ S) (hap : ‖a - p‖ ≤ M) :
      |(a - x).im| ≤ 2 * ε * M := by
    rw [show a - x = (a - p) - (x - p) by ring, sub_im]
    refine (abs_sub _ _).trans ?_
    have ha' := (hcone p hp a ha).trans (mul_le_mul_of_nonneg_left hap he.le)
    have hx' := (hcone p hp x hx).trans (mul_le_mul_of_nonneg_left hxp he.le)
    linarith
  have h := area_bound t _ _ hz' he huM hvM (him y hy hyp) (him z hz hzp)
  unfold M at h
  rw [mul_pow, ← mul_assoc] at h
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hsmall (pow_pos hu _))

/-- For every triangle shape the two-point bound is optimal, even allowing
reflections and allowing either exceptional point in any of the three slots. -/
theorem sharp (t : ℂ) (hnt : t ≠ star t) :
    ∃ h : ℂ ≃ₜ ℂ, (1 : ℂ) ∈ J h ∧ (-1 : ℂ) ∈ J h ∧
      ¬ Hit (J h) {1,-1} (1-t) t (-1) ∧
      ¬ Hit (J h) {1,-1} (1-star t) (star t) (-1) := by
  have hi : 0 < |t.im| := abs_pos.mpr (fun e => hnt (conj_eq_iff_im.mpr e).symm)
  let ε := |t.im| / (8 * (1 + ‖t‖)^2)
  have he : 0 < ε := by unfold ε; positivity
  have hsmall : 4 * ε * (1 + ‖t‖)^2 < |t.im| := by
    have hmul : ε * (8 * (1 + ‖t‖)^2) = |t.im| :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨h,h1,h2,hcone⟩ := cusp ε he
  refine ⟨h,h1,h2,no_hit_cone _ _ _ _ he hsmall hcone,
    no_hit_cone _ _ _ _ he ?_ hcone⟩
  rw [norm_star, Complex.star_def, conj_im, abs_neg]
  exact hsmall

end Tri
