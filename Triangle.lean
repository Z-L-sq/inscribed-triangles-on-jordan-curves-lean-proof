import Tri.Normalized
import Tri.MetricShape

/-!
# Inscribing a fixed triangle through a vertex

See 'fixed_triangle' at the bottom for the sharp bound.
The input is any noncollinear u, v, w in the complex plane.
Only vertices have to lie on the curve. The side-length test allows
reflections and the marked point can have any of the three roles.
-/

noncomputable section
open Set
namespace Tri
variable {u v w p q r : ℂ} {B : Set ℂ}

/-- A triangle with all three vertices in B, one of them at p, whose
three side lengths are those of (u,v,w) times a common positive scale. -/
def InscribedAt (B : Set ℂ) (u v w p : ℂ) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (p = x ∨ p = y ∨ p = z) ∧ Proportional u v w x y z

/-- Points of B which are not vertices of any such triangle. -/
def Exceptional (B : Set ℂ) (u v w : ℂ) : Set ℂ :=
  {p | p ∈ B ∧ ¬ InscribedAt B u v w p}

lemma inscribed_iff (h : Noncollinear u v w) :
    InscribedAt B u v w p ↔ Vertex B (shape u v w) p := by
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,hp,hd⟩
    exact ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,hp,(proportional_iff h hxy).mp hd⟩
  · rintro ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,hp,he⟩
    exact ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,hp,(proportional_iff h hxy).mpr he⟩

lemma exceptional_eq (h : Noncollinear u v w) :
    Exceptional B u v w = exceptions B (shape u v w) := by
  ext p
  exact and_congr_right fun _ => not_congr (inscribed_iff h)

/-- A version with three explicitly given marks. -/
theorem three_points (hj : Jordan B) (h : Noncollinear u v w)
    (hp : p ∈ B) (hq : q ∈ B) (hr : r ∈ B) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    InscribedAt B u v w p ∨ InscribedAt B u v w q ∨ InscribedAt B u v w r := by
  have sub : ({p,q,r} : Set ℂ) ⊆ B := by
    intro s hs
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    exact hs.elim (fun e => e.symm ▸ hp) (fun d => d.elim (fun e => e.symm ▸ hq) (fun e => e.symm ▸ hr))
  have ht : Three {p,q,r} := ⟨p,by simp,q,by simp,r,by simp,hpq,hpr,hqr⟩
  obtain ⟨s,hs,hv⟩ := marked hj.nice h.skew sub ht
  have he := (inscribed_iff h).mpr hv
  simp only [mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl|rfl|rfl
  · exact .inl he
  · exact .inr (.inl he)
  · exact .inr (.inr he)

/-- The bound even holds for compact path-connected planar sets
which stay preconnected upon removing any one point. -/
theorem general_bound (hn : Nice B) (h : Noncollinear u v w) :
    (Exceptional B u v w).encard ≤ 2 := by
  rw [exceptional_eq h]
  exact at_most_two hn h.skew

/-- Every Jordan curve has at most two exceptional points.
'encard' counts infinite sets as infinity. -/
theorem jordan_bound (hj : Jordan B) (h : Noncollinear u v w) :
    (Exceptional B u v w).encard ≤ 2 :=
  general_bound hj.nice h

/-- For every shape the exact exceptional pair can be 1 and -1. -/
theorem exact_pair (h : Noncollinear u v w) :
    ∃ B : Set ℂ, Jordan B ∧ Exceptional B u v w = {1,-1} := by
  obtain ⟨B,hj,he⟩ := attainable h.skew
  exact ⟨B,hj,(exceptional_eq h).trans he⟩

/-- Both the universal bound and its sharpness for each prescribed shape. -/
theorem fixed_triangle (u v w : ℂ) (h : Noncollinear u v w) :
    (∀ B : Set ℂ, Jordan B → (Exceptional B u v w).encard ≤ 2) ∧
    (∃ B : Set ℂ, Jordan B ∧ (Exceptional B u v w).encard = 2) := by
  refine ⟨fun _ hj => jordan_bound hj h, ?_⟩
  obtain ⟨B,hj,he⟩ := exact_pair h
  exact ⟨B,hj,by rw [he,encard_pair (by norm_num : (1 : ℂ) ≠ -1)]⟩

end Tri
