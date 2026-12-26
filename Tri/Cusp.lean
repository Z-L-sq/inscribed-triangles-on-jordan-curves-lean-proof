import Tri.Base

/-!
A plane homeomorphism pinching the unit circle into two opposite cusps.
Its vertical component is a positive multiple of a cubic, strictly
increasing even at the origin, with continuous inverse.
-/
noncomputable section

open Set Metric Complex

namespace Tri

private theorem cube_surj : Function.Surjective (fun y : ℝ => y ^ 3) := by
  intro z
  let R := max |z| 1
  have hR : 1 ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hR3 : |z| ≤ R ^ 3 :=
    (le_max_left _ _).trans (le_self_pow₀ hR (by decide))
  have hmem : z ∈ Icc ((-R) ^ 3) (R ^ 3) := by
    rw [show (-R) ^ 3 = -(R ^ 3) by ring]
    exact abs_le.mp hR3
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc (f := fun y : ℝ => y ^ 3)
    (neg_le_self hR0) (by fun_prop) hmem
  exact ⟨y, hy⟩

private def cubeHomeo : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun y : ℝ => y ^ 3)
    (Odd.strictMono_pow (by decide : Odd 3)) cube_surj).toHomeomorph

/-- Both tips see the whole boundary inside cones of arbitrarily small aperture. -/
theorem cusp (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℂ ≃ₜ ℂ, (1 : ℂ) ∈ J h ∧ (-1 : ℂ) ∈ J h ∧
      ∀ p ∈ ({1, -1} : Set ℂ), ∀ x ∈ J h, |(x - p).im| ≤ ε * ‖x - p‖ := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let r := cubeHomeo.trans (Homeomorph.mulLeft₀ (ε / 2) (by positivity))
  let h := (e.trans ((Homeomorph.refl ℝ).prodCongr r)).trans e.symm
  have hre (z : ℂ) : (h z).re = z.re := rfl
  have him (z : ℂ) : (h z).im = (ε/2) * z.im ^ 3 := rfl
  refine ⟨h, ⟨1, by simp, ?_⟩, ⟨-1, by simp, ?_⟩, ?_⟩
  · apply Complex.ext <;> simp [hre, him]
  · apply Complex.ext <;> simp [hre, him]
  intro p hp x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hn := mem_sphere_zero_iff_norm.mp hz
  have hl := Complex.sq_norm_sub_sq_re z
  rw [hn, one_pow] at hl
  have h3 : |z.im| ^ 3 ≤ z.im ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) ((abs_im_le_norm z).trans hn.le) (by decide)
  have hpi : p.im = 0 := by
    rcases hp with rfl | hp
    · simp
    · rw [mem_singleton_iff.mp hp]
      simp
  have hbound : z.im ^ 2 ≤ 2 * |(h z - p).re| := by
    rw [sub_re, hre]
    rcases hp with rfl | hp
    · rw [one_re]
      nlinarith [sq_nonneg (z.re - 1), neg_le_abs (z.re - 1)]
    · rw [mem_singleton_iff.mp hp, neg_re, one_re]
      nlinarith [sq_nonneg (z.re + 1), le_abs_self (z.re - -1)]
  have h2 : z.im ^ 2 ≤ 2 * ‖h z - p‖ :=
    hbound.trans (mul_le_mul_of_nonneg_left (abs_re_le_norm _) (by norm_num))
  rw [sub_im, hpi, sub_zero, him, abs_mul, abs_pow, abs_of_pos (half_pos hε)]
  calc
    _ ≤ ε / 2 * (2 * ‖h z - p‖) :=
      mul_le_mul_of_nonneg_left (h3.trans h2) (half_pos hε).le
    _ = _ := by ring
end Tri
