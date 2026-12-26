import Tri.Base

noncomputable section
open Set Complex Topology
open scoped Real

namespace Tri

private theorem exp_kernel_discrete : DiscreteTopology {z : ℂ // Complex.exp z = 1} := by
  refine discreteTopology_iff_isOpen_singleton.mpr ?_
  intro x
  let g : {z : ℂ // Complex.exp z = 1} → ℝ := fun z => ((z : ℂ) - x).im
  have hg : Continuous g := Complex.continuous_im.comp (continuous_subtype_val.sub continuous_const)
  have hx : ({x} : Set {z : ℂ // Complex.exp z = 1}) = g ⁻¹' Ioo (-π) π := by
    ext y
    constructor
    · rintro rfl
      simp [g, Real.pi_pos]
    · intro hy
      have e : Complex.exp ((y : ℂ) - x) = 1 := by
        rw [Complex.exp_sub, y.property, x.property, div_one]
      have h := Complex.log_exp (x := (y : ℂ) - x) hy.1 hy.2.le
      rw [e, Complex.log_one] at h
      exact Subtype.ext (sub_eq_zero.mp h.symm)
  rw [hx]
  exact isOpen_Ioo.preimage hg

/-- A local branch of the complex logarithm at a nonzero point gives an explicit
trivialization of the exponential projection. -/
theorem exp_cover : IsCoveringMap
    (fun z : ℂ ↦ (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {w : ℂ // w ≠ 0})) := by
  let B := {w : ℂ // w ≠ 0}
  let f : ℂ → B := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  let D := {z : ℂ // Complex.exp z = 1}
  change IsCoveringMap f
  intro x
  let U : Set B := {w | (w : ℂ) / x ∈ Complex.slitPlane}
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.div_const (x : ℂ))
  have hx : x ∈ U := by
    change (x : ℂ) / x ∈ Complex.slitPlane
    rw [div_self x.property]
    exact Complex.one_mem_slitPlane
  have hf : Continuous f := Complex.continuous_exp.subtype_mk _
  let L : U → ℂ := fun w => Complex.log (w.val.val / x.val) + Complex.log x.val
  have hL : Continuous L := by
    have hc : Continuous (fun w : U => w.val.val / x.val) :=
      (continuous_subtype_val.comp continuous_subtype_val).div_const _
    exact (hc.clog (fun w => w.property)).add continuous_const
  have he (w : U) : Complex.exp (L w) = w.val.val := by
    dsimp [L]
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero w.val.property x.property),
      Complex.exp_log x.property, div_mul_cancel₀ _ x.property]
  let base : (f ⁻¹' U) → U := fun z => ⟨f z.val, z.property⟩
  have hb : Continuous base := (hf.comp continuous_subtype_val).subtype_mk _
  have diff (z : f ⁻¹' U) : Complex.exp (z.val - L (base z)) = 1 := by
    rw [Complex.exp_sub, he]
    exact div_self (Complex.exp_ne_zero _)
  have sum (w : U) (d : D) : f (d.val + L w) = w.val := by
    apply Subtype.ext
    change Complex.exp (d.val + L w) = w.val.val
    rw [Complex.exp_add, d.property, he, one_mul]
  let forward : (f ⁻¹' U) → U × D := fun z =>
    (base z, ⟨z.val - L (base z), diff z⟩)
  let backward : U × D → (f ⁻¹' U) := fun v =>
    ⟨v.2.val + L v.1, show f (v.2.val + L v.1) ∈ U by rw [sum]; exact v.1.property⟩
  have h : IsEvenlyCovered f x D := by
    refine ⟨exp_kernel_discrete, U, hx, hU, hU.preimage hf,
      { toFun := forward
        invFun := backward
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }, fun _ => rfl⟩
    · intro z
      exact Subtype.ext (sub_add_cancel _ _)
    · rintro ⟨w,d⟩
      have hw : base (backward (w,d)) = w := Subtype.ext (sum w d)
      refine Prod.ext hw (Subtype.ext ?_)
      change (d.val + L w) - L (base (backward (w,d))) = d.val
      rw [hw, add_sub_cancel_right]
    · exact hb.prodMk ((continuous_subtype_val.sub (hL.comp hb)).subtype_mk _)
    · exact ((continuous_subtype_val.comp continuous_snd).add
        (hL.comp continuous_fst)).subtype_mk _
  exact h.to_isEvenlyCovered_preimage

end Tri
