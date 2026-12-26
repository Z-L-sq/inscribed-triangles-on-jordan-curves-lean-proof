import Tri.IndexBase

/-!
A Jordan curve is the image of a continuous injection of the circle.
Only compactness, path connectedness and connectedness after puncturing are
needed for the index argument. In particular no extension of the injection
to a homeomorphism of the plane is assumed.
-/
noncomputable section
open Set Topology Metric Complex
open scoped Real
namespace Tri

def Jordan (B : Set ℂ) : Prop :=
  ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = B

/-- Polar parametrization, with the removed point at both ends of the interval. -/
private lemma punct_unit {u : ℂ} (hu : ‖u‖ = 1) :
    IsPreconnected (sphere (0 : ℂ) 1 \ {u}) := by
  let f := fun t : ℝ => -u * exp (t * I)
  have hun : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact zero_lt_one)
  have fend : f π = u := by simp [f, exp_pi_mul_I]
  have eq : sphere (0 : ℂ) 1 \ {u} = f '' Ioo (-π) π := by
    ext z
    constructor
    · rintro ⟨hz,hzu⟩
      have hn : ‖z / -u‖ = 1 := by
        rw [norm_div, norm_neg, hu, mem_sphere_zero_iff_norm.mp hz, div_one]
      obtain ⟨t, ht, he⟩ := Complex.norm_eq_one_iff'.mp hn
      have hf : f t = z := by
        dsimp [f]
        rw [he, mul_div_cancel₀ _ (neg_ne_zero.mpr hun)]
      refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, hf⟩
      intro e
      exact hzu (mem_singleton_iff.mpr (hf.symm.trans ((congrArg f e).trans fend)))
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
      · simp [f, hu]
      · intro he
        have eq' := (mem_singleton_iff.mp he).trans fend.symm
        have eq'' : exp (t * I) = exp (π * I) :=
          mul_left_cancel₀ (neg_ne_zero.mpr hun) eq'
        have et := congrArg Complex.arg eq''
        rw [Complex.exp_mul_I, Complex.exp_mul_I,
          arg_cos_add_sin_mul_I ⟨ht.1, ht.2.le⟩,
          arg_cos_add_sin_mul_I ⟨neg_lt_self Real.pi_pos, le_rfl⟩] at et
        exact ht.2.ne et
  rw [eq]
  exact isPreconnected_Ioo.image f (by unfold f; fun_prop)

private theorem unit_range : range (Subtype.val : Circle → ℂ) = sphere 0 1 :=
  Subtype.range_val (s := sphere (0 : ℂ) 1)

theorem Jordan.nice {B : Set ℂ} (h : Jordan B) : Nice B := by
  obtain ⟨γ, hγ, hi, rfl⟩ := h
  refine ⟨isCompact_range hγ, ?_, ?_⟩
  · have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    letI : PathConnectedSpace Circle := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere hr (0 : ℂ) (r := 1) zero_le_one)
    exact isPathConnected_range hγ
  · rintro _ ⟨u, rfl⟩
    have hc : IsPreconnected (univ \ {u}) := by
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      rw [image_diff Subtype.val_injective, image_singleton, image_univ]
      change IsPreconnected (range (Subtype.val : Circle → ℂ) \ {(u : ℂ)})
      rw [unit_range]
      exact punct_unit u.norm_coe
    have hpre := hc.image γ hγ.continuousOn
    rwa [image_diff hi, image_singleton, image_univ] at hpre

theorem Jordan.chart (h : ℂ ≃ₜ ℂ) : Jordan (J h) := by
  refine ⟨h ∘ (Subtype.val : Circle → ℂ), h.continuous.comp continuous_subtype_val,
    h.injective.comp Circle.coe_injective, ?_⟩
  rw [range_comp, unit_range]
  rfl

end Tri
