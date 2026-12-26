import Triangle

/-! Audit the exact statement with every geometry definition expanded. -/
open Set
namespace Audit

/-- No Tri definitions occur in the statement below. The curve parameter
is an arbitrary continuous injection from the circle into the complex plane. -/
theorem checked (u v w : ℂ)
    (h : (v-u).re * (w-u).im ≠ (v-u).im * (w-u).re) :
    let bad := fun (γ : Circle → ℂ) =>
      {p : ℂ | p ∈ range γ ∧ ¬
        ∃ x ∈ range γ, ∃ y ∈ range γ, ∃ z ∈ range γ,
          x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (p = x ∨ p = y ∨ p = z) ∧
          ∃ k : ℝ, 0 < k ∧ dist x y = k * dist u v ∧
            dist x z = k * dist u w ∧ dist y z = k * dist v w}
    (∀ γ : Circle → ℂ, Continuous γ → Function.Injective γ → (bad γ).encard ≤ 2) ∧
    (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ (bad γ).encard = 2) := by
  obtain ⟨upper,lower⟩ := Tri.fixed_triangle u v w h
  obtain ⟨_,⟨γ,hc,hi,rfl⟩,he⟩ := lower
  exact ⟨fun δ cd id' => upper (range δ) ⟨δ,cd,id',rfl⟩, γ,hc,hi,he⟩

#print axioms Tri.proportional_iff
#print axioms Tri.three_points
#print axioms Tri.general_bound
#print axioms Tri.jordan_bound
#print axioms Tri.exact_pair
#print axioms Tri.fixed_triangle
#print axioms Audit.checked
#check Audit.checked

end Audit
