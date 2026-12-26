import Tri.Base
noncomputable section
open Set Metric Complex Topology
namespace Tri

def HasLogOn {α : Type} [TopologicalSpace α] (D : Set α) (f : α → ℂ) : Prop :=
  ∃ L : α → ℂ, ContinuousOn L D ∧ ∀ x ∈ D, Complex.exp (L x) = f x

def omega (B : Set ℂ) : Set ℂ := {w | w ∉ B ∧ ¬ HasLogOn B (fun z => z - w)}
def fill (B : Set ℂ) := B ∪ omega B

structure Nice (B : Set ℂ) : Prop where
  compact : IsCompact B
  paths : IsPathConnected B
  punct : ∀ p ∈ B, IsPreconnected (B \ {p})

end Tri
