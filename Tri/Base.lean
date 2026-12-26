import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Contrapose
noncomputable section
open Set Metric Complex Topology
namespace Tri

def sim (p l x : ℂ) := p + l * (x - p)

def F (a b c x y z : ℂ) := a * x + b * y + c * z

def Hit (J P : Set ℂ) (a b c : ℂ) : Prop :=
  ∃ x ∈ J, ∃ y ∈ J, ∃ z ∈ J, (x ∈ P ∨ y ∈ P ∨ z ∈ P) ∧
    ¬ (x = y ∧ y = z) ∧ F a b c x y z = 0

def J (h : ℂ ≃ₜ ℂ) : Set ℂ := h '' sphere 0 1

end Tri
