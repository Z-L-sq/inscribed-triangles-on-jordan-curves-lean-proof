import Tri.Base

/-!
The complex normalization of an ordered triangle agrees with the usual metric
definition of similarity. The two choices of orientation are exactly the two
points with the prescribed distances to the normalized endpoints 0 and 1.
-/
noncomputable section
open Complex
namespace Tri

def shape (u v w : ℂ) : ℂ := (w-u)/(v-u)

def Noncollinear (u v w : ℂ) : Prop :=
  (v-u).re * (w-u).im ≠ (v-u).im * (w-u).re

def Proportional (u v w x y z : ℂ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ dist x y = k * dist u v ∧ dist x z = k * dist u w ∧
    dist y z = k * dist v w

lemma Noncollinear.left_ne {u v w : ℂ} (h : Noncollinear u v w) : u ≠ v := by
  rintro rfl
  exact h (by simp)

theorem Noncollinear.skew {u v w : ℂ} (h : Noncollinear u v w) :
    shape u v w ≠ star (shape u v w) := by
  intro he
  have hi := conj_eq_iff_im.mp he.symm
  have hd : normSq (v-u) ≠ 0 :=
    (normSq_pos.mpr (sub_ne_zero.mpr h.left_ne.symm)).ne'
  rw [shape, div_im, ← sub_div] at hi
  apply h
  rcases div_eq_zero_iff.mp hi with hn | hn
  · linear_combination sub_eq_zero.mp hn
  · exact (hd hn).elim

private lemma norm_shape (u v w : ℂ) : ‖shape u v w‖ = dist u w / dist u v := by
  rw [shape, norm_div, dist_eq_norm, dist_eq_norm, norm_sub_rev w u, norm_sub_rev v u]

private lemma norm_shape_sub_one {u v : ℂ} (huv : u ≠ v) (w : ℂ) :
    ‖shape u v w - 1‖ = dist v w / dist u v := by
  rw [shape, div_sub_one (sub_ne_zero.mpr huv.symm), sub_sub_sub_cancel_right,
    norm_div, dist_eq_norm, dist_eq_norm, norm_sub_rev w v, norm_sub_rev v u]

private lemma two_norms_iff (s t : ℂ) :
    ‖s‖ = ‖t‖ ∧ ‖s - 1‖ = ‖t - 1‖ ↔ s = t ∨ s = star t := by
  constructor
  · rintro ⟨h₀,h₁⟩
    have e₀ := congrArg (fun r : ℝ => r^2) h₀
    have e₁ := congrArg (fun r : ℝ => r^2) h₁
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero] at e₀ e₁
    have hr : s.re = t.re := by linarith
    rw [hr] at e₀
    have hi : s.im^2 = t.im^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with e|e
    · exact .inl (Complex.ext hr e)
    · exact .inr (Complex.ext hr e)
  · rintro (rfl|rfl)
    · exact ⟨rfl,rfl⟩
    · exact ⟨norm_star _, by rw [← star_one (R := ℂ), ← star_sub, norm_star, star_one]⟩

private lemma proportional_iff_ratios {u v w x y z : ℂ} (huv : u ≠ v) (hxy : x ≠ y) :
    Proportional u v w x y z ↔
      dist x z / dist x y = dist u w / dist u v ∧
      dist y z / dist x y = dist v w / dist u v := by
  constructor
  · rintro ⟨k,hk,e₀,e₁,e₂⟩
    rw [e₀,e₁,e₂]
    exact ⟨mul_div_mul_left _ _ hk.ne', mul_div_mul_left _ _ hk.ne'⟩
  · have hd := dist_pos.mpr huv
    have he := dist_pos.mpr hxy
    have step (a b : ℝ) (e : a / dist x y = b / dist u v) :
        a = dist x y / dist u v * b := by
      rw [div_mul_eq_mul_div, eq_div_iff hd.ne', mul_comm (dist x y)]
      exact (div_eq_div_iff he.ne' hd.ne').mp e
    rintro ⟨e₁,e₂⟩
    exact ⟨_, div_pos he hd, (div_mul_cancel₀ _ hd.ne').symm, step _ _ e₁, step _ _ e₂⟩

/-- The ordered side lengths are proportional exactly for the normalized shape
or its mirror. -/
theorem proportional_iff {u v w x y z : ℂ} (h : Noncollinear u v w) (hxy : x ≠ y) :
    Proportional u v w x y z ↔
      (z = x + shape u v w * (y - x) ∨ z = x + star (shape u v w) * (y - x)) := by
  have step (s : ℂ) : shape x y z = s ↔ z = x + s * (y-x) := by
    rw [shape, div_eq_iff (sub_ne_zero.mpr hxy.symm), sub_eq_iff_eq_add']
  rw [proportional_iff_ratios h.left_ne hxy, ← norm_shape, ← norm_shape,
    ← norm_shape_sub_one hxy, ← norm_shape_sub_one h.left_ne, two_norms_iff, step, step]

end Tri
