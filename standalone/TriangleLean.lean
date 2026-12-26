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
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Choose
import Mathlib.Data.Set.Card

/-!
# A sharp bound for inscribed triangles on Jordan curves
Lean 4.24.0 and Mathlib v4.24.0. This file imports only Mathlib modules.

Search for 'theorem checked' at the end for the expanded statement in
terms of continuous circle injections and ordinary Euclidean distances.
The file ends with the kernel axiom audit. The general upper bound is
'Tri.general_bound', and 'Tri.exact_pair' supplies sharpness.
-/

/-! ## Tri.Base -/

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

end

/-! ## Tri.IndexBase -/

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

end

/-! ## Tri.IndexOpen -/

/-!
# Basic geometry of the logarithmic filling

A nonvanishing function can be multiplied or divided by a continuous ratio in the
slit plane without affecting existence of a continuous logarithm. This yields local
constancy off the boundary and the strict farthest-point estimate.
-/

noncomputable section
open Set Metric Complex Topology
namespace Tri

private lemma ratio_slit {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ‖u - v‖ ≤ ‖v‖) : u / v ∈ slitPlane := by
  have h1 : ‖u / v - 1‖ ≤ 1 := by
    rw [div_sub_one hv, norm_div, div_le_iff₀ (norm_pos_iff.mpr hv), one_mul]
    exact h
  rw [mem_slitPlane_iff]
  by_cases him : (u / v).im = 0
  · left
    have h2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h1)).1
    rw [Complex.sub_re, Complex.one_re] at h2
    have hne : (u / v).re ≠ 0 := by
      intro he
      apply div_ne_zero hu hv
      exact Complex.ext he him
    exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
  · exact Or.inr him

private lemma log_transfer {B : Set ℂ} {f g : ℂ → ℂ}
    (cf : ContinuousOn f B) (cg : ContinuousOn g B)
    (nf : ∀ z ∈ B, f z ≠ 0) (ng : ∀ z ∈ B, g z ≠ 0)
    (close : ∀ z ∈ B, ‖f z - g z‖ ≤ ‖g z‖) :
    HasLogOn B f ↔ HasLogOn B g := by
  have cr := (cf.div cg ng).clog (fun z hz => ratio_slit (nf z hz) (ng z hz) (close z hz))
  constructor
  · rintro ⟨L, hL, eL⟩
    refine ⟨_, hL.sub cr, ?_⟩
    intro z hz
    change Complex.exp (L z - Complex.log (f z / g z)) = g z
    rw [Complex.exp_sub, eL z hz, Complex.exp_log (div_ne_zero (nf z hz) (ng z hz)),
      div_div_cancel₀ (nf z hz)]
  · rintro ⟨L, hL, eL⟩
    refine ⟨_, cr.add hL, ?_⟩
    intro z hz
    change Complex.exp (Complex.log (f z / g z) + L z) = f z
    rw [Complex.exp_add, eL z hz, Complex.exp_log (div_ne_zero (nf z hz) (ng z hz)),
      div_mul_cancel₀ _ (ng z hz)]

private theorem log_near {B : Set ℂ} (h : Nice B) {w : ℂ} (hw : w ∉ B) :
    ∃ ε > 0, ∀ u ∈ ball w ε, u ∉ B ∧
      (HasLogOn B (fun z => z - u) ↔ HasLogOn B (fun z => z - w)) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp h.compact.isClosed.isOpen_compl w hw
  refine ⟨ε, hε, ?_⟩
  intro u hu
  have hnu : u ∉ B := hb hu
  refine ⟨hnu, log_transfer (by fun_prop) (by fun_prop) ?_ ?_ ?_⟩
  · exact fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hnu)
  · exact fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw)
  · intro z hz
    have lb : ε ≤ dist z w := le_of_not_gt (fun he => hb (Metric.mem_ball.mpr he) hz)
    rw [show z - u - (z - w) = w - u by ring, ← dist_eq_norm, dist_comm, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hu).le.trans lb

theorem omega_open {B : Set ℂ} (h : Nice B) : IsOpen (omega B) := by
  apply Metric.isOpen_iff.mpr
  intro w hw
  obtain ⟨ε, hε, hb⟩ := log_near h hw.1
  exact ⟨ε, hε, fun u hu => ⟨(hb u hu).1, fun e => hw.2 ((hb u hu).2.mp e)⟩⟩

theorem fill_closed {B : Set ℂ} (h : Nice B) : IsClosed (fill B) := by
  apply isOpen_compl_iff.mp
  apply Metric.isOpen_iff.mpr
  intro w hw
  have hwB : w ∉ B := fun he => hw (Or.inl he)
  have hwL : HasLogOn B (fun z => z - w) := by
    by_contra hn
    exact hw (Or.inr ⟨hwB, hn⟩)
  obtain ⟨ε, hε, hb⟩ := log_near h hwB
  refine ⟨ε, hε, ?_⟩
  intro u hu he
  exact he.elim (hb u hu).1 (fun hs => hs.2 ((hb u hu).2.mpr hwL))

/-- No point of the logarithmic interior can maximize distance from a boundary point.
The constant comparison function is the displacement from w to p. -/
theorem omega_lt {B : Set ℂ} (_h : Nice B) {p w : ℂ} (hp : p ∈ B) (hw : w ∈ omega B) :
    ∃ y ∈ B, ‖w - p‖ < ‖y - p‖ := by
  by_contra hn
  have hpw : p - w ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hp hw.1)
  apply hw.2
  apply (log_transfer (f := fun z => z - w) (g := fun _ => p - w)
    (by fun_prop) continuousOn_const
    (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw.1))
    (fun _ _ => hpw) ?_).mpr
  · exact ⟨fun _ => Complex.log (p - w), continuousOn_const, fun _ _ => Complex.exp_log hpw⟩
  · intro z hz
    rw [show z - w - (p - w) = z - p by ring, norm_sub_rev p w]
    exact le_of_not_gt (fun he => hn ⟨z,hz,he⟩)

end Tri

end

/-! ## Tri.IndexNest -/

/-!
The set `fill B` consists of B and every point outside B about which
the curve has no continuous logarithm. No disk parametrization is needed.
-/

noncomputable section

open Set Metric Complex Topology

namespace Tri

variable {B : Set ℂ} {p l : ℂ}

private lemma punct_side (h : Nice B) {U V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V)
    (hcover : fill B \ {p} ⊆ U ∪ V)
    (hx : ((fill B \ {p}) ∩ U).Nonempty)
    (hy : ((fill B \ {p}) ∩ V).Nonempty)
    (hempty : ¬ ((B \ {p}) ∩ V).Nonempty) :
    ((fill B \ {p}) ∩ (U ∩ V)).Nonempty := by
  -- A side that misses the punctured boundary would split the punctured plane.
  have incl : ∀ x ∈ fill B \ {p}, x ∈ V → x ∈ omega B := by
    intro x hx' hxV
    rcases hx'.1 with hxB | hxO
    · exact (hempty ⟨x,⟨hxB,hx'.2⟩,hxV⟩).elim
    · exact hxO
  have cover : ({p}ᶜ : Set ℂ) ⊆ (U ∪ (fill B)ᶜ) ∪ (V ∩ omega B) := by
    intro x hx'
    by_cases hxF : x ∈ fill B
    · rcases hcover ⟨hxF, hx'⟩ with hU | hV
      · exact Or.inl (Or.inl hU)
      · exact Or.inr ⟨hV, incl x ⟨hxF, hx'⟩ hV⟩
    · exact Or.inl (Or.inr hxF)
  have pc : IsPreconnected ({p}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) p).2
  obtain ⟨x,hxF,hxU⟩ := hx
  obtain ⟨y,hyF,hyV⟩ := hy
  obtain ⟨z,hzp,hzU,hzV,hzO⟩ := pc _ _
    (hu.union (fill_closed h).isOpen_compl) (hv.inter (omega_open h)) cover
    ⟨x,hxF.2,Or.inl hxU⟩ ⟨y,hyF.2,hyV,incl y hyF hyV⟩
  have hzF : z ∈ fill B := Or.inr hzO
  exact ⟨z,⟨hzF,hzp⟩,hzU.resolve_right (fun hneg => hneg hzF),hzV⟩

theorem fill_punct {B : Set ℂ} (h : Nice B) {p : ℂ} (hp : p ∈ B) :
    IsPreconnected (fill B \ {p}) := by
  intro u v hu hv hcover hx hy
  by_cases hv' : ((B \ {p}) ∩ v).Nonempty
  · by_cases hu' : ((B \ {p}) ∩ u).Nonempty
    · obtain ⟨x,hxB,hxuv⟩ := h.punct p hp u v hu hv
        (fun _ hw => hcover ⟨Or.inl hw.1,hw.2⟩) hu' hv'
      exact ⟨x,⟨Or.inl hxB.1,hxB.2⟩,hxuv⟩
    · obtain ⟨x,hxB,hxv,hxu⟩ := punct_side h hv hu
        (by rw [union_comm]; exact hcover) hy hx hu'
      exact ⟨x,hxB,hxu,hxv⟩
  · exact punct_side h hu hv hcover hx hy hv'

/-- A connected image in the complement cannot pass from `omega B` into its
exterior. -/
lemma index_propagate {B D : Set ℂ} (h : Nice B) (hD : IsPreconnected D)
    {f : ℂ → ℂ} (hf : Continuous f) (ha : ∀ z ∈ D, f z ∉ B)
    {z : ℂ} (hz : z ∈ D) (hi : f z ∈ omega B) :
    MapsTo f D (omega B) := by
  intro w hw
  by_contra hn
  have cover : D ⊆ (f ⁻¹' omega B) ∪ (f ⁻¹' (fill B)ᶜ) := by
    intro y hy
    by_cases hyO : f y ∈ omega B
    · exact Or.inl hyO
    · exact Or.inr (show f y ∉ fill B from fun e => hyO (e.resolve_left (ha y hy)))
  have hwout : f w ∉ fill B := fun e => hn (e.resolve_left (ha w hw))
  obtain ⟨_,_,hO,hnot⟩ := hD _ _ ((omega_open h).preimage hf)
    ((fill_closed h).isOpen_compl.preimage hf) cover ⟨z,hz,hi⟩ ⟨w,hw,hwout⟩
  exact hnot (Or.inr hO)

namespace IndexNest

lemma sim_inv (hl : l ≠ 0) (p x : ℂ) : sim p l⁻¹ (sim p l x) = x := by
  simp [sim, hl]

lemma sim_ne {x : ℂ} (hl : l ≠ 0) (hxp : x ≠ p) : sim p l x ≠ p := by
  simpa [sim] using mul_ne_zero hl (sub_ne_zero.mpr hxp)

lemma inv_avoid (hl : l ≠ 0) (avoid : ∀ z ∈ B, z ≠ p → sim p l z ∉ B) :
    ∀ z ∈ B, z ≠ p → sim p l⁻¹ z ∉ B := by
  intro z hz hzp he
  apply avoid _ he (sim_ne (inv_ne_zero hl) hzp)
  simpa only [inv_inv] using ((sim_inv (inv_ne_zero hl) p z).symm ▸ hz :
    sim p (l⁻¹)⁻¹ (sim p l⁻¹ z) ∈ B)

/-- A rotation and dilation carrying the punctured boundary into the nonzero
index region must strictly contract. -/
lemma lt_one (h : Nice B) (hp : p ∈ B)
    (ha : MapsTo (sim p l) (B \ {p}) (omega B)) (hne : (B \ {p}).Nonempty) :
    ‖l‖ < 1 := by
  obtain ⟨m,hm,ha'⟩ := h.compact.exists_isMaxOn ⟨p,hp⟩
    (continuous_id.sub (continuous_const (y := p))).norm.continuousOn
  have bound : ∀ z ∈ B, ‖z - p‖ ≤ ‖m - p‖ := isMaxOn_iff.mp ha'
  obtain ⟨x,hx,hxp⟩ := hne
  have hmne : m ≠ p := by
    rintro rfl
    have nz := norm_pos_iff.mpr (sub_ne_zero.mpr (show x ≠ m from hxp))
    exact (not_lt_of_ge (bound x hx)) (by simpa using nz)
  obtain ⟨y,hy,hymax⟩ := omega_lt h hp (ha (show m ∈ B \ {p} from ⟨hm,hmne⟩))
  have lt := lt_of_lt_of_le hymax (bound y hy)
  rw [sim, add_sub_cancel_left, norm_mul] at lt
  exact lt_of_not_ge fun hge => (not_lt_of_ge (le_mul_of_one_le_left (norm_nonneg _) hge)) lt

end IndexNest

open IndexNest in
theorem index_into {B : Set ℂ} (h : Nice B) {p l : ℂ} (hp : p ∈ B) (hl : l ≠ 0)
    (avoid : ∀ x ∈ B, x ≠ p → sim p l x ∉ B)
    (meet : ∃ x ∈ B, x ≠ p ∧ sim p l x ∈ omega B) :
    MapsTo (sim p l) (fill B \ {p}) (omega B) ∧ ‖l‖ < 1 := by
  obtain ⟨x,hx,hxp,hxi⟩ := meet
  have hx' : x ∈ B \ {p} := ⟨hx,hxp⟩
  have hai : MapsTo (sim p l) (B \ {p}) (omega B) :=
    index_propagate h (h.punct p hp) (by unfold sim; fun_prop)
      (fun y hy => avoid y hy.1 hy.2) hx' hxi
  have hs := lt_one h hp hai ⟨x,hx'⟩
  refine ⟨?_,hs⟩
  have ha : ∀ z ∈ fill B \ {p}, sim p l z ∉ B := by
    intro z hz hbad
    rcases hz.1 with hzB | hzO
    · exact avoid z hzB hz.2 hbad
    · have hbad' : sim p l z ∈ B \ {p} := ⟨hbad,sim_ne hl hz.2⟩
      have hinv : MapsTo (sim p l⁻¹) (B \ {p}) (omega B) :=
        index_propagate h (h.punct p hp) (by unfold sim; fun_prop)
          (fun y hy => inv_avoid hl avoid y hy.1 hy.2) hbad'
          ((sim_inv hl p z).symm ▸ hzO)
      have hs' := lt_one h hp hinv ⟨x,hx'⟩
      rw [norm_inv] at hs'
      exact (not_lt_of_ge ((one_le_inv₀ (norm_pos_iff.mpr hl)).mpr hs.le)) hs'
  exact index_propagate h (fill_punct h hp) (by unfold sim; fun_prop) ha
    (show x ∈ fill B \ {p} from ⟨Or.inl hx,hxp⟩) hxi

end Tri

end

/-! ## Tri.Faces -/

/-!
# The three-point obstruction

Each coordinate face is allowed its own continuous logarithm. Instead of constructing
one global logarithm, we cancel the changes of branch on pairwise intersections.
The expression `delta i j` below uses a second difference, so changing the logarithm
on any one face by an additive constant has no effect.
-/

noncomputable section
open Set Complex
namespace Tri

/-- Every fibre of the complex exponential is countable, hence totally disconnected. -/
theorem exp_const_on {s : Set ℂ} (hs : IsPreconnected s) {f : ℂ → ℂ}
    (hf : ContinuousOn f s) {w : ℂ} (he : ∀ x ∈ s, Complex.exp (f x) = w)
    {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have hsub : f '' s ⊆ Complex.exp ⁻¹' {w} := by
    rintro _ ⟨u, hu, rfl⟩
    exact he u hu
  exact (Set.countable_singleton w).preimage_cexp.isTotallyDisconnected _ hsub
    (hs.image f hf) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

private theorem log_change {s : Set ℂ} (hs : IsPreconnected s) {f g : ℂ → ℂ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (he : ∀ x ∈ s, Complex.exp (f x) = Complex.exp (g x))
    {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) : f x - g x = f y - g y :=
  exp_const_on hs (hf.sub hg) (w := 1)
    (fun t ht => Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (he t ht)) hx hy

private abbrev face (D : Set ℂ) (p : ℂ) := (D ×ˢ D) \ {(p,p)}

private lemma left_mem {D : Set ℂ} {p x y : ℂ} (hx : x ∈ D) (hy : y ∈ D)
    (hn : x ≠ p) : (x,y) ∈ face D p := by
  exact ⟨⟨hx, hy⟩, fun h => hn (congrArg Prod.fst (show (x,y) = (p,p) from h))⟩

private lemma right_mem {D : Set ℂ} {p x y : ℂ} (hx : x ∈ D) (hy : y ∈ D)
    (hn : y ≠ p) : (x,y) ∈ face D p := by
  exact ⟨⟨hx, hy⟩, fun h => hn (congrArg Prod.snd (show (x,y) = (p,p) from h))⟩

private def delta (X Z : ℂ → ℂ × ℂ → ℂ) (i j : ℂ) :=
  (X i (i,j) - Z i (j,j)) - (X i (j,i) - Z i (i,j))

section Compare
variable {D P : Set ℂ} {a b c : ℂ} {X Y Z : ℂ → ℂ × ℂ → ℂ}

private def IsFaceLog (D P : Set ℂ) (a b c : ℂ) (L : ℂ → ℂ × ℂ → ℂ) : Prop :=
  ∀ p ∈ P, ContinuousOn (L p) (face D p) ∧
    ∀ t ∈ face D p, Complex.exp (L p t) = F a b c p t.1 t.2

/-- The branch-independent discrepancy at i has exponential -1. -/
private lemma delta_exp (hp : P ⊆ D) (hs : a + b + c = 0)
    (hX : IsFaceLog D P a b c X) (hZ : IsFaceLog D P c a b Z)
    {i j : ℂ} (hi : i ∈ P) (hj : j ∈ D) (hne : j ≠ i) :
    Complex.exp (delta X Z i j) = -1 := by
  have s := hp hi
  have h₁ := right_mem s hj hne
  have h₂ := left_mem hj hj hne
  have h₃ := left_mem hj s hne
  have he : Complex.exp (X i (j,i)) = Complex.exp (Z i (i,j)) := by
    rw [(hX i hi).2 _ h₃, (hZ i hi).2 _ h₁]
    dsimp [F]
    ring
  have ha : Complex.exp (X i (i,j)) = -Complex.exp (Z i (j,j)) := by
    rw [(hX i hi).2 _ h₁, (hZ i hi).2 _ h₂]
    dsimp [F]
    linear_combination (i + j) * hs
  rw [delta, Complex.exp_sub, Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he, div_one,
    Complex.exp_sub, ha, neg_div, div_self (Complex.exp_ne_zero _)]

private lemma delta_const (hp : P ⊆ D) (hpun : ∀ p ∈ P, IsPreconnected (D \ {p}))
    (hs : a + b + c = 0) (hX : IsFaceLog D P a b c X) (hZ : IsFaceLog D P c a b Z)
    {i j k : ℂ} (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (hj' : j ≠ i) (hk' : k ≠ i) :
    delta X Z i j = delta X Z i k := by
  have s := hp hi
  have cu : ContinuousOn (delta X Z i) (D \ {i}) := by
    have h₁ : MapsTo (fun w => (i,w)) (D \ {i}) (face D i) :=
      fun _ hw => right_mem s hw.1 hw.2
    have h₂ : MapsTo (fun w => (w,w)) (D \ {i}) (face D i) :=
      fun _ hw => left_mem hw.1 hw.1 hw.2
    have h₃ : MapsTo (fun w => (w,i)) (D \ {i}) (face D i) :=
      fun _ hw => left_mem hw.1 s hw.2
    have hL := (hX i hi).1
    have hR := (hZ i hi).1
    have hid := continuousOn_id' (D \ {i})
    exact ((hL.comp' (continuousOn_const.prodMk hid) h₁).sub
      (hR.comp' (hid.prodMk hid) h₂)).sub
      ((hL.comp' (hid.prodMk continuousOn_const) h₃).sub
        (hR.comp' (continuousOn_const.prodMk hid) h₁))
  exact exp_const_on (hpun _ hi) cu (fun _ hw => delta_exp hp hs hX hZ hi hw.1 hw.2)
    ⟨hp hj, hj'⟩ ⟨hp hk, hk'⟩

/-- Compare X and Z on the line with x=i and z=j. The free coordinate can vary
in D except for the diagonal point when i=j. -/
private lemma changeXZ (hp : P ⊆ D) (hconn : IsPreconnected D)
    (hpun : ∀ p ∈ P, IsPreconnected (D \ {p}))
    (hX : IsFaceLog D P a b c X) (hZ : IsFaceLog D P c a b Z)
    {i j u v : ℂ} (hi : i ∈ P) (hj : j ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (nu : i = j → u ≠ i) (nv : i = j → v ≠ i) :
    X i (u,j) - Z j (i,u) = X i (v,j) - Z j (i,v) := by
  let s := {w ∈ D | i = j → w ≠ i}
  have hsc : IsPreconnected s := by
    by_cases h : i = j
    · have heq : s = D \ {i} := by ext; simp [s, h]
      exact heq.symm ▸ hpun _ hi
    · have heq : s = D := by ext; simp [s, h]
      exact heq.symm ▸ hconn
  have hx : MapsTo (fun w => (w,j)) s (face D i) := by
    intro w hw
    by_cases e : i = j
    · exact left_mem hw.1 (hp hj) (hw.2 e)
    · exact right_mem hw.1 (hp hj) (Ne.symm e)
  have hz : MapsTo (fun w => (i,w)) s (face D j) := by
    intro w hw
    by_cases e : i = j
    · exact right_mem (hp hi) hw.1 (e ▸ hw.2 e)
    · exact left_mem (hp hi) hw.1 e
  have hid := continuousOn_id' s
  refine log_change hsc ((hX _ hi).1.comp' (hid.prodMk continuousOn_const) hx)
    ((hZ _ hj).1.comp' (continuousOn_const.prodMk hid) hz) ?_
    ⟨hp hu, nu⟩ ⟨hp hv, nv⟩
  intro w hw
  exact ((hX _ hi).2 _ (hx hw)).trans (Eq.trans (by dsimp [F]; ring)
    ((hZ _ hj).2 _ (hz hw)).symm)

private lemma changeXY (hp : P ⊆ D) (hconn : IsPreconnected D)
    (hX : IsFaceLog D P a b c X) (hY : IsFaceLog D P b a c Y)
    {i j u v : ℂ} (hi : i ∈ P) (hj : j ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (hne : i ≠ j) :
    X i (j,u) - Y j (i,u) = X i (j,v) - Y j (i,v) := by
  have hx : MapsTo (fun w => (j,w)) D (face D i) :=
    fun _ hw => left_mem (hp hj) hw hne.symm
  have hy : MapsTo (fun w => (i,w)) D (face D j) :=
    fun _ hw => left_mem (hp hi) hw hne
  have hid := continuousOn_id' D
  refine log_change hconn ((hX _ hi).1.comp' (continuousOn_const.prodMk hid) hx)
    ((hY _ hj).1.comp' (continuousOn_const.prodMk hid) hy) ?_ (hp hu) (hp hv)
  intro w hw
  exact ((hX _ hi).2 _ (hx hw)).trans (Eq.trans (by dsimp [F]; ring)
    ((hY _ hj).2 _ (hy hw)).symm)

private lemma changeYZ (hp : P ⊆ D) (hconn : IsPreconnected D)
    (hY : IsFaceLog D P b a c Y) (hZ : IsFaceLog D P c a b Z)
    {i j u v : ℂ} (hi : i ∈ P) (hj : j ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (hne : i ≠ j) :
    Y i (u,j) - Z j (u,i) = Y i (v,j) - Z j (v,i) := by
  have hy : MapsTo (fun w => (w,j)) D (face D i) :=
    fun _ hw => right_mem hw (hp hj) hne.symm
  have hz : MapsTo (fun w => (w,i)) D (face D j) :=
    fun _ hw => right_mem hw (hp hi) hne
  have hid := continuousOn_id' D
  refine log_change hconn ((hY _ hi).1.comp' (hid.prodMk continuousOn_const) hy)
    ((hZ _ hj).1.comp' (hid.prodMk continuousOn_const) hz) ?_ (hp hu) (hp hv)
  intro w hw
  exact ((hY _ hi).2 _ (hy hw)).trans (Eq.trans (by dsimp [F]; ring)
    ((hZ _ hj).2 _ (hz hw)).symm)

private lemma delta_anti (hp : P ⊆ D) (hconn : IsPreconnected D)
    (hpun : ∀ p ∈ P, IsPreconnected (D \ {p}))
    (hX : IsFaceLog D P a b c X) (hY : IsFaceLog D P b a c Y)
    (hZ : IsFaceLog D P c a b Z)
    {i j k : ℂ} (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    delta X Z i j + delta X Z j i = 0 := by
  have h₁ := changeXZ hp hconn hpun hX hZ hi hj hi hk
    (fun h => (ij h).elim) (fun _ => ik.symm)
  have h₂ := changeXZ hp hconn hpun hX hZ hj hi hj hk
    (fun h => (ij h.symm).elim) (fun _ => jk.symm)
  have h₃ := changeXZ hp hconn hpun hX hZ hi hi hj hk (fun _ => ij.symm) (fun _ => ik.symm)
  have h₄ := changeXZ hp hconn hpun hX hZ hj hj hi hk (fun _ => ij) (fun _ => jk.symm)
  have h₅ := changeXY hp hconn hX hY hi hk hj hi ik
  have h₆ := changeXY hp hconn hX hY hj hk hi hj jk
  have h₇ := changeYZ hp hconn hY hZ hk hj hi hj jk.symm
  have h₈ := changeYZ hp hconn hY hZ hk hi hj hi ik.symm
  unfold delta
  linear_combination h₁ + h₂ - h₃ - h₄ + h₅ + h₆ + h₇ + h₈

end Compare

/-- The three necessary types of faces. Only points in P are fixed. -/
def Logs (D P : Set ℂ) (a b c : ℂ) := ∀ p ∈ P, ∃ L : ℂ × ℂ → ℂ,
    ContinuousOn L ((D ×ˢ D) \ {(p,p)}) ∧
      ∀ t ∈ (D ×ˢ D) \ {(p,p)}, Complex.exp (L t) = F a b c p t.1 t.2

/-- If there are three marked points, the three families of continuous
logarithms cannot coexist. -/
theorem faces_false {D P : Set ℂ} {a b c : ℂ} (hp : P ⊆ D)
    (h3 : ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, p ≠ q ∧ p ≠ r ∧ q ≠ r)
    (hconn : IsPreconnected D) (hpun : ∀ p ∈ P, IsPreconnected (D \ {p}))
    (hs : a+b+c=0) (lx : Logs D P a b c) (ly : Logs D P b a c)
    (lz : Logs D P c a b) : False := by
  choose! X cX eX using lx
  choose! Y cY eY using ly
  choose! Z cZ eZ using lz
  have hX : IsFaceLog D P a b c X := fun i hi => ⟨cX i hi, eX i hi⟩
  have hY : IsFaceLog D P b a c Y := fun i hi => ⟨cY i hi, eY i hi⟩
  have hZ : IsFaceLog D P c a b Z := fun i hi => ⟨cZ i hi, eZ i hi⟩
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := h3
  have s₁ := delta_anti hp hconn hpun hX hY hZ hi hj hk ij ik jk
  have s₂ := delta_anti hp hconn hpun hX hY hZ hi hk hj ik ij jk.symm
  have s₃ := delta_anti hp hconn hpun hX hY hZ hj hk hi jk ij.symm ik.symm
  have e₁ := delta_const hp hpun hs hX hZ hi hj hk ij.symm ik.symm
  have e₂ := delta_const hp hpun hs hX hZ hj hi hk ij jk.symm
  have e₃ := delta_const hp hpun hs hX hZ hk hi hj ik jk
  have zd : delta X Z i j = 0 := by
    linear_combination (s₁ + s₂ - s₃ + e₁ - e₂ - e₃) / 2
  have bad := delta_exp hp hs hX hZ hi (hp hj) ij.symm
  rw [zd, Complex.exp_zero] at bad
  norm_num at bad

end Tri

end

/-! ## Tri.Rotate -/

/-!
Two non-real conjugate multipliers cannot both preserve a nonempty open
connected region on which there is a continuous logarithm about their centre.
-/
noncomputable section
open Set Metric Topology Filter
namespace Tri

/-- Consecutive terms of a convergent subsequence of powers on the circle
have quotient tending to one. Only positivity of the exponent is needed. -/
private theorem circle_returns {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ Tendsto (fun i ↦ u ^ k i) atTop (𝓝 1) := by
  have hn : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hmem : ∀ n : ℕ, u ^ n ∈ sphere (0 : ℂ) 1 := by
    intro n
    simp [norm_pow, hu]
  obtain ⟨a, ha, s, hs, ht⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    (x := fun n ↦ u ^ n) hmem
  have ha0 : a ≠ 0 := by
    intro he
    simp [he] at ha
  refine ⟨fun i ↦ s (i + 1) - s i, fun i ↦ Nat.sub_pos_of_lt (hs (Nat.lt_succ_self i)), ?_⟩
  have ht' := (ht.comp (tendsto_add_atTop_nat 1)).div ht ha0
  rw [div_self ha0] at ht'
  apply ht'.congr
  intro i
  change u ^ s (i + 1) / u ^ s i = u ^ (s (i + 1) - s i)
  rw [pow_sub₀ _ hn (hs (Nat.lt_succ_self i)).le, div_eq_mul_inv]

/-- The log increment under a similarity is continuous and has values
in a countable exponential fibre, hence is constant. -/
private theorem log_step {D : Set ℂ} {p l : ℂ} {L : ℂ → ℂ} (hc : IsPreconnected D)
    (hL : ContinuousOn L D) (he : ∀ z ∈ D, Complex.exp (L z) = z - p)
    (ht : MapsTo (sim p l) D D) {w : ℂ} (hw : w ∈ D) :
    ∃ d : ℂ, Complex.exp d = l ∧ ∀ z ∈ D, L (sim p l z) = L z + d := by
  let f : ℂ → ℂ := fun z ↦ L (sim p l z) - L z
  have hsc : Continuous (sim p l) := by unfold sim; fun_prop
  have hfc : ContinuousOn f D := (hL.comp hsc.continuousOn ht).sub hL
  have hexp : ∀ z ∈ D, Complex.exp (f z) = l := by
    intro z hz
    have hne : z - p ≠ 0 := (he z hz) ▸ Complex.exp_ne_zero (L z)
    dsimp [f]
    rw [Complex.exp_sub, he _ (ht hz), he _ hz, sim, add_sub_cancel_left,
      mul_div_cancel_right₀ _ hne]
  have hsub : f '' D ⊆ Complex.exp ⁻¹' ({l} : Set ℂ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hexp z hz
  have huniq : (f '' D).Subsingleton :=
    (Set.countable_singleton l).preimage_cexp.isTotallyDisconnected _ hsub (hc.image f hfc)
  refine ⟨f w, hexp w hw, ?_⟩
  intro z hz
  exact sub_eq_iff_eq_add'.mp (huniq (mem_image_of_mem f hz) (mem_image_of_mem f hw))

/-- Iterate a log increment and the underlying similarity together. -/
private theorem log_pow {D : Set ℂ} {p l d : ℂ} {L : ℂ → ℂ}
    (ht : MapsTo (sim p l) D D) (hstep : ∀ z ∈ D, L (sim p l z) = L z + d)
    {z : ℂ} (hz : z ∈ D) (n : ℕ) :
    sim p (l ^ n) z ∈ D ∧ L (sim p (l ^ n) z) = L z + (n : ℂ) * d := by
  induction n with
  | zero =>
    have e : sim p (l ^ 0) z = z := by unfold sim; ring
    rw [e]
    simp [hz]
  | succ n ih =>
    have e : sim p (l ^ (n + 1)) z = sim p l (sim p (l ^ n) z) := by
      unfold sim
      ring
    rw [e, hstep _ ih.1, ih.2]
    exact ⟨ht ih.1, by push_cast; ring⟩

theorem rotate_contra {D : Set ℂ} {p l : ℂ} (hop : IsOpen D) (hne : D.Nonempty)
    (hc : IsPreconnected D) (hl : l ≠ 0) (hnr : l ≠ star l)
    (ht : MapsTo (sim p l) D D) (hs : MapsTo (sim p (star l)) D D)
    (log : ∃ L : ℂ → ℂ, ContinuousOn L D ∧ ∀ z ∈ D, Complex.exp (L z) = z-p) :
    False := by
  obtain ⟨L, hL, he⟩ := log
  obtain ⟨w, hw⟩ := hne
  obtain ⟨d, hd, hdstep⟩ := log_step hc hL he ht hw
  obtain ⟨e, he', hestep⟩ := log_step hc hL he hs hw
  have hne' : d ≠ e := by
    intro h
    exact hnr (hd.symm.trans ((congrArg Complex.exp h).trans he'))
  have hpos : 0 < ‖d - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne')
  have hstar : star l ≠ 0 := by simpa using hl
  have hunit : ‖l / star l‖ = 1 := by
    rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hl)]
  obtain ⟨k, hk, hret⟩ := circle_returns hunit
  let y (i : ℕ) : ℂ := sim p ((l / star l) ^ k i) w
  have hy : Tendsto y atTop (𝓝 w) := by
    have h : Continuous (fun u : ℂ ↦ sim p u w) := by unfold sim; fun_prop
    have hlim := (h.tendsto _).comp hret
    have e1 : sim p 1 w = w := by unfold sim; ring
    change Tendsto y atTop (𝓝 (sim p 1 w)) at hlim
    rwa [e1] at hlim
  have hlim : Tendsto (fun i ↦ L (y i)) atTop (𝓝 (L w)) :=
    ((hL w hw).continuousAt (hop.mem_nhds hw)).tendsto.comp hy
  obtain ⟨i, hi, hlt⟩ := ((hy.eventually (hop.eventually_mem hw)).and
    (hlim.eventually (ball_mem_nhds (L w) hpos))).exists
  change y i ∈ D at hi
  change L (y i) ∈ ball (L w) ‖d - e‖ at hlt
  rw [mem_ball, dist_eq_norm] at hlt
  have hmeet : sim p (star l ^ k i) (y i) = sim p (l ^ k i) w := by
    dsimp only [y, sim]
    rw [add_sub_cancel_left, ← mul_assoc, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hstar)]
  have hind := (log_pow hs hestep hi (k i)).2
  rw [hmeet, (log_pow ht hdstep hw (k i)).2] at hind
  have hdiff : L (y i) - L w = (k i : ℂ) * (d - e) := by linear_combination -hind
  rw [hdiff, norm_mul, Complex.norm_natCast] at hlt
  have hki : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
  exact (not_lt_of_ge (le_mul_of_one_le_left hpos.le hki)) hlt

end Tri

end

/-! ## Tri.IndexRotate -/

/-!
The index region need not be connected. The two similarity images nevertheless
land in a common open component since the similarities commute.
-/
noncomputable section
open Set
namespace Tri

theorem index_rotate {B : Set ℂ} {p l : ℂ} (hp : p ∈ B) (hop : IsOpen (omega B))
    (hne : (omega B).Nonempty) (hc : IsPreconnected (fill B \ {p})) (hl : l ≠ 0)
    (hnr : l ≠ star l) (ht : MapsTo (sim p l) (fill B \ {p}) (omega B))
    (hs : MapsTo (sim p (star l)) (fill B \ {p}) (omega B))
    (log : HasLogOn (omega B) (fun z => z-p)) : False := by
  have hinc : omega B ⊆ fill B \ {p} := by
    intro x hx
    exact ⟨Or.inr hx, fun hxp ↦ hx.1 ((mem_singleton_iff.mp hxp).symm ▸ hp)⟩
  obtain ⟨w, hw⟩ := hne
  let q := sim p l (sim p (star l) w)
  have hq : q ∈ omega B := ht (hinc (hs (hinc hw)))
  have hqt : q ∈ sim p l '' (fill B \ {p}) :=
    ⟨_, hinc (hs (hinc hw)), rfl⟩
  have hqs : q ∈ sim p (star l) '' (fill B \ {p}) := by
    refine ⟨_, hinc (ht (hinc hw)), ?_⟩
    unfold q sim
    ring
  let D := connectedComponentIn (omega B) q
  have hsub : D ⊆ omega B := connectedComponentIn_subset _ _
  have hmap (m : ℂ) (h : MapsTo (sim p m) (fill B \ {p}) (omega B))
      (hm : q ∈ sim p m '' (fill B \ {p})) : MapsTo (sim p m) D D := by
    have hcm : Continuous (sim p m) := by unfold sim; fun_prop
    have him := (hc.image _ hcm.continuousOn).subset_connectedComponentIn hm h.image_subset
    intro x hx
    exact him (mem_image_of_mem _ (hinc (hsub hx)))
  obtain ⟨L, hL, he⟩ := log
  exact rotate_contra (D := D) hop.connectedComponentIn ⟨q, mem_connectedComponentIn hq⟩
    isPreconnected_connectedComponentIn hl hnr (hmap _ ht hqt) (hmap _ hs hqs)
    ⟨L, hL.mono hsub, fun z hz ↦ he z (hsub hz)⟩

end Tri

end

/-! ## Tri.ExpCover -/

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

end

/-! ## Tri.BoundaryLog -/

/-!
# A logarithm relative to a point of the curve

No separation theorem is required. At a rightmost point of the curve,
the continuous branch is obtained from the logarithm on the right half-plane.
A path in the curve then transports that branch to any prescribed point.
-/

noncomputable section
open Set Complex Topology
namespace Tri

private theorem log_from_right {B : Set ℂ} {w : ℂ} (hw : w ∉ B)
    (hr : ∀ z ∈ B, z.re ≤ w.re) : HasLogOn B (fun z => z - w) := by
  have hn : ∀ z ∈ B, w ≠ z := fun z hz e => hw (e.symm ▸ hz)
  have hsp : ∀ z ∈ B, w - z ∈ slitPlane := by
    intro z hz
    rw [mem_slitPlane_iff, sub_re, sub_im]
    rcases (hr z hz).lt_or_eq with h | h
    · exact Or.inl (sub_pos.mpr h)
    · exact Or.inr (sub_ne_zero.mpr (fun he => hn z hz (Complex.ext h.symm he)))
  refine ⟨fun z => Complex.log (w - z) + Complex.log (-1), ?_, ?_⟩
  · exact ((continuous_const.sub continuous_id).continuousOn.clog hsp).add continuousOn_const
  · intro z hz
    rw [Complex.exp_add, Complex.exp_log (sub_ne_zero.mpr (hn z hz)),
      Complex.exp_log (neg_ne_zero.mpr one_ne_zero)]
    ring

/-- A continuous logarithm of the displacement from any point on the boundary
exists throughout the entire nonzero-index region, even if it is disconnected. -/
theorem boundary_log {B : Set ℂ} (h : Nice B) {p : ℂ} (hp : p ∈ B) :
    HasLogOn (omega B) (fun z => z - p) := by
  classical
  obtain ⟨q, hq, hmax⟩ := h.compact.exists_isMaxOn ⟨p, hp⟩ continuous_re.continuousOn
  have hlt (z : omega B) : z.val.re < q.re := by
    by_contra! hge
    exact z.property.2 (log_from_right z.property.1 fun _ hx => le_trans (hmax hx) hge)
  obtain ⟨γ, hγ⟩ := h.paths.joinedIn q hq p hp
  have hn (t : unitInterval) (z : omega B) : z.val ≠ γ t :=
    fun he => z.property.1 (he.symm ▸ hγ t)
  let G : C(unitInterval × (omega B), {w : ℂ // w ≠ 0}) :=
    ⟨fun tz => ⟨tz.2.val - γ tz.1, sub_ne_zero.mpr (hn _ _)⟩,
     ((continuous_subtype_val.comp continuous_snd).sub (γ.continuous.comp continuous_fst)).subtype_mk _⟩
  let init : C(omega B, ℂ) :=
    ⟨fun z => Complex.log (q - z.val) + Complex.log (-1),
      (((continuous_const (y := q)).sub (continuous_subtype_val (p := fun z => z ∈ omega B))).clog
        (fun z => mem_slitPlane_iff.mpr (Or.inl (by
          rw [sub_re]
          exact sub_pos.mpr (hlt z))))).add continuous_const⟩
  have hi : ∀ z : omega B, G (0, z) = ⟨Complex.exp (init z), Complex.exp_ne_zero _⟩ := by
    intro z
    have hqz : q ≠ z.val := fun he => z.property.1 (he ▸ hq)
    apply Subtype.ext
    change z.val - γ 0 = Complex.exp (Complex.log (q - z.val) + Complex.log (-1))
    rw [γ.source, Complex.exp_add, Complex.exp_log (sub_ne_zero.mpr hqz),
      Complex.exp_log (neg_ne_zero.mpr one_ne_zero)]
    ring
  let g := exp_cover.liftHomotopy G init hi
  let L : ℂ → ℂ := fun z => if hz : z ∈ omega B then g (1, ⟨z, hz⟩) else 0
  have hL (z : omega B) : L z.val = g (1, z) := by simp [L, z.property]
  refine ⟨L, continuousOn_iff_continuous_restrict.mpr ?_, ?_⟩
  · exact (g.continuous.comp (Continuous.prodMk_right 1)).congr (fun z => (hL z).symm)
  · intro z hz
    rw [show L z = g (1, ⟨z, hz⟩) from hL ⟨z, hz⟩]
    have hh := congrArg Subtype.val
      (congr_fun (exp_cover.liftHomotopy_lifts G init hi) (1, ⟨z, hz⟩))
    change Complex.exp (g (1, ⟨z, hz⟩)) = z - γ 1 at hh
    rwa [γ.target] at hh

end Tri

end

/-! ## Tri.Propagation -/

/-!
A failed slice logarithm forces both input similarities to map the filled
punctured set into the nonzero-index region, at **all** marked centres.
Since their multipliers have modulus less than one, this also singles out
one coefficient of strictly largest modulus.
-/
noncomputable section
open Set Complex
namespace Tri
variable {B P : Set ℂ} {a b c p q : ℂ}

def Three (P : Set ℂ) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, p ≠ q ∧ p ≠ r ∧ q ≠ r

lemma Three.fresh (h : Three P) (u v : ℂ) : ∃ w ∈ P, w ≠ u ∧ w ≠ v := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := h
  by_contra! hf
  have alt (x : ℂ) (hx : x ∈ P) : x = u ∨ x = v := or_iff_not_imp_left.mpr (hf x hx)
  rcases alt i hi with hi'|hi' <;> rcases alt j hj with hj'|hj' <;>
    rcases alt k hk with hk'|hk' <;> grind

structure Miss (B P : Set ℂ) (a b c : ℂ) : Prop where
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  hs : a+b+c=0
  no : ¬ Hit B P a b c

lemma Miss.swap (h : Miss B P a b c) : Miss B P b a c := by
  refine ⟨h.hb,h.ha,h.hc,by rw [add_comm b, h.hs],?_⟩
  rintro ⟨x,hx,y,hy,z,hz,hP,hne,he⟩
  refine h.no ⟨y,hy,x,hx,z,hz,?_,?_,?_⟩
  · exact hP.elim (fun v => .inr (.inl v))
      (fun v => v.elim Or.inl (fun w => .inr (.inr w)))
  · exact fun eq => hne ⟨eq.1.symm,eq.1.trans eq.2⟩
  · unfold F at *
    linear_combination he

lemma Miss.turn (h : Miss B P a b c) : Miss B P c a b := by
  refine ⟨h.hc,h.ha,h.hb,by linear_combination h.hs,?_⟩
  rintro ⟨x,hx,y,hy,z,hz,hP,hne,he⟩
  refine h.no ⟨y,hy,z,hz,x,hx,?_,?_,?_⟩
  · exact hP.elim (fun v => .inr (.inr v)) (fun v => v.elim Or.inl (fun w => .inr (.inl w)))
  · exact fun eq => hne ⟨(eq.1.trans eq.2).symm,eq.1⟩
  · unfold F at *
    linear_combination he

def Inward (B : Set ℂ) (p b c : ℂ) : Prop :=
  MapsTo (sim p (-b / c)) (fill B \ {p}) (omega B) ∧ ‖b‖ < ‖c‖

def Dominant (B P : Set ℂ) (a b c : ℂ) : Prop :=
  ∀ p ∈ P, Inward B p b c ∧ Inward B p a c

lemma Dominant.swap (d : Dominant B P a b c) : Dominant B P b a c :=
  fun p hp => (d p hp).symm

def AnyDom (B P : Set ℂ) (a b c : ℂ) : Prop :=
  Dominant B P a b c ∨ Dominant B P b c a ∨ Dominant B P c a b

lemma AnyDom.turn (d : AnyDom B P a b c) : AnyDom B P c a b :=
  d.elim (fun h => .inr (.inl h)) (fun h => h.elim (fun v => .inr (.inr v)) Or.inl)

lemma AnyDom.swap (d : AnyDom B P a b c) : AnyDom B P b a c :=
  d.elim (fun h => .inl h.swap)
    (fun h => h.elim (fun v => .inr (.inr v.swap)) (fun v => .inr (.inl v.swap)))

lemma Miss.factor (h : Miss B P a b c) (x y z : ℂ) :
    F a b c x y z = c * (z - sim x (-b / c) y) := by
  unfold F sim
  have hc := h.hc
  field_simp
  linear_combination x * h.hs

lemma Miss.avoid (h : Miss B P a b c) (hp : p ∈ P) (hb : p ∈ B) :
    ∀ x ∈ B, x ≠ p → sim p (-b / c) x ∉ B := by
  intro x hx hn he
  exact h.no ⟨p,hb,x,hx,_,he,.inl hp,fun e => hn e.1.symm,
    by rw [h.factor, sub_self, mul_zero]⟩

lemma Miss.inward (h : Miss B P a b c) (nice : Nice B) (sub : P ⊆ B) (hp : p ∈ P)
    (m : ∃ x ∈ B, x ≠ p ∧ sim p (-b / c) x ∈ omega B) : Inward B p b c := by
  obtain ⟨hd,hl⟩ := index_into nice (sub hp) (div_ne_zero (neg_ne_zero.mpr h.hb) h.hc)
    (h.avoid hp (sub hp)) m
  rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr h.hc)] at hl
  exact ⟨hd,hl⟩

lemma Miss.transfer (h : Miss B P a b c) (nice : Nice B) (sub : P ⊆ B)
    (hp : p ∈ P) (hq : q ∈ P) (hn : q ≠ p) (v : Inward B p b c) : Inward B q a c := by
  apply h.swap.inward nice sub hq
  have eq : sim q (-a / c) p = sim p (-b / c) q := by
    have hc := h.hc
    unfold sim
    field_simp
    linear_combination (q-p) * h.hs
  exact ⟨p,sub hp,hn.symm,eq.symm ▸ v.1 (show q ∈ fill B \ {p} from ⟨Or.inl (sub hq),hn⟩)⟩

lemma Miss.dominant (h : Miss B P a b c) (nice : Nice B) (sub : P ⊆ B)
    (tr : Three P) (hp : p ∈ P) (v : Inward B p b c) : Dominant B P a b c := by
  have all (r : ℂ) (hr : r ∈ P) : Inward B r b c := by
    obtain ⟨q,hq,qp,qr⟩ := tr.fresh p r
    exact h.swap.transfer nice sub hq hr qr.symm (h.transfer nice sub hp hq qp v)
  intro r hr
  obtain ⟨q,hq,qr,_⟩ := tr.fresh r r
  exact ⟨all r hr, h.transfer nice sub hq hr qr.symm (all q hq)⟩

lemma Miss.slice (h : Miss B P a b c) (nice : Nice B) (sub : P ⊆ B)
    (tr : Three P) (nd : ¬ Dominant B P a b c) (hp : p ∈ P)
    (y : ℂ) (hy : y ∈ B) (hn : y ≠ p) :
    HasLogOn B (fun z => F a b c p y z) := by
  have ok : HasLogOn B (fun z => z - sim p (-b / c) y) := by
    by_contra hf
    exact nd (h.dominant nice sub tr hp
      (h.inward nice sub hp ⟨y,hy,hn,h.avoid hp (sub hp) y hy hn,hf⟩))
  obtain ⟨L,hl,he⟩ := ok
  refine ⟨fun z => Complex.log c + L z, continuousOn_const.add hl, fun z hz => ?_⟩
  rw [Complex.exp_add, Complex.exp_log h.hc, he z hz]
  exact (h.factor p y z).symm

end Tri

end

/-! ## Tri.Strips -/

/-!
# Continuous logarithms on a punctured product

First choose a logarithm on each slice `{x} × D` and normalize its value at
`(x,b)` using a fixed logarithm on the transversal `A × {b}`. For nearby
`a`, compactness of `D` keeps all ratios `f (a,z) / f (x,z)` in the slit plane.
The principal logarithm of this ratio gives a jointly continuous local
formula for the normalized branches, by connectedness of `D`.

When `A` is obtained by removing one point from `D`, two such products
cover the punctured square. The final lemma glues their logarithms.
-/

noncomputable section
open Set Complex Filter Topology
namespace Tri

set_option maxHeartbeats 500000 in
private theorem stripLift {D A : Set ℂ} {f : ℂ × ℂ → ℂ} (hc : IsCompact D)
    (hd : IsPreconnected D) (hf : Continuous f)
    (hs : ∀ x ∈ A, HasLogOn D (fun y => f (x,y)))
    (b : ℂ) (hb : b ∈ D) (ht : HasLogOn A (fun x => f (x,b))) :
    ∃ L : ℂ × ℂ → ℂ, ContinuousOn L (A ×ˢ D) ∧ ∀ t ∈ A ×ˢ D, Complex.exp (L t) = f t := by
  classical
  obtain ⟨M, hM, hMe⟩ := ht
  choose! k hk hke using hs
  let L : ℂ × ℂ → ℂ := fun t => k t.1 t.2 - k t.1 b + M t.1
  have Lc (x : ℂ) (hx : x ∈ A) : ContinuousOn (fun y => L (x,y)) D :=
    ((hk x hx).sub (continuousOn_const (c := k x b))).add (continuousOn_const (c := M x))
  have Le (x : ℂ) (hx : x ∈ A) (y : ℂ) (hy : y ∈ D) : Complex.exp (L (x,y)) = f (x,y) := by
    simp only [L, Complex.exp_add, Complex.exp_sub, hke x hx y hy, hMe x hx,
      ← hke x hx b hb, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  have nz (x : ℂ) (hx : x ∈ A) (y : ℂ) (hy : y ∈ D) : f (x,y) ≠ 0 :=
    Le x hx y hy ▸ Complex.exp_ne_zero _
  refine ⟨L, ?_, fun t ht => Le _ ht.1 _ ht.2⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  let r : ℂ × ℂ → ℂ := fun t => f t / f (x,t.2)
  have rc (t : ℂ × ℂ) (h : t.2 ∈ D) : ContinuousAt r t :=
    hf.continuousAt.div (hf.comp (continuous_const.prodMk continuous_snd)).continuousAt
      (nz x hx t.2 h)
  have ok : ({x} ×ˢ D) ⊆ interior (r ⁻¹' slitPlane) := by
    rintro ⟨a,c⟩ ⟨ha,hc'⟩
    change a=x at ha
    subst a
    apply mem_interior_iff_mem_nhds.mpr
    refine (rc _ hc') (isOpen_slitPlane.mem_nhds ?_)
    simp only [r, div_self (nz x hx c hc'), one_mem_slitPlane]
  obtain ⟨U,V,hU,_,hxU,hdV,hUV⟩ := generalized_tube_lemma isCompact_singleton hc isOpen_interior ok
  have rslit (a : ℂ) (ha : a ∈ U) (c : ℂ) (hc' : c ∈ D) : r (a,c) ∈ slitPlane :=
    show (a,c) ∈ (r ⁻¹' slitPlane) from interior_subset (hUV ⟨ha, hdV hc'⟩)
  have hxu := singleton_subset_iff.mp hxU
  have realign (a : ℂ) (ha : a ∈ A) (hu : a ∈ U) (c : ℂ) (hc' : c ∈ D) :
      L (a,c) = (L (x,c) + Complex.log (r (a,c))) -
        (L (x,b) + Complex.log (r (a,b))) + M a := by
    have hlog : ContinuousOn (fun z => Complex.log (r (a,z))) D := by
      intro z hz
      exact ((rc (a,z) hz).comp (f := fun w => (a,w)) (Continuous.prodMk_right a).continuousAt).clog
        (rslit a hu z hz) |>.continuousWithinAt
    have same (z : ℂ) (hz : z ∈ D) :
        Complex.exp (L (a,z) - (L (x,z) + Complex.log (r (a,z)))) = 1 := by
      apply Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
      rw [Le _ ha _ hz, Complex.exp_add, Le _ hx _ hz, Complex.exp_log
        (div_ne_zero (nz _ ha _ hz) (nz _ hx _ hz)), mul_div_cancel₀ _ (nz _ hx _ hz)]
    have ee := exp_const_on hd ((Lc a ha).sub ((Lc x hx).add hlog)) same hc' hb
    have he : L (a,b) = M a := by simp [L]
    rw [he] at ee
    linear_combination ee
  have k1 := (Lc x hx).comp' (continuous_snd.continuousOn (s := A ×ˢ D))
    (fun s hs => hs.2)
  have k2 := hM.comp' (continuous_fst.continuousOn (s := A ×ˢ D)) (fun s hs => hs.1)
  let R : ℂ × ℂ → ℂ := fun t => L (x,t.2) + Complex.log (r t) -
      (L (x,b) + Complex.log (r (t.1,b))) + M t.1
  have hR : ContinuousWithinAt R (A ×ˢ D) (x,y) := by
    have k3 : ContinuousAt (fun t : ℂ × ℂ => r (t.1,b)) (x,y) :=
      (rc (x,b) hb).comp (x := (x,y)) (f := fun s : ℂ × ℂ => (s.1,b))
        (continuous_fst.prodMk continuous_const).continuousAt
    have k4 : ContinuousAt (fun t : ℂ × ℂ => L (x,b) + Complex.log (r (t.1,b))) (x,y) :=
      continuousAt_const.add (k3.clog (rslit x hxu b hb))
    exact (((k1 (x,y) ⟨hx,hy⟩).add ((rc (x,y) hy).clog (rslit x hxu y hy)).continuousWithinAt).sub
      k4.continuousWithinAt).add (k2 (x,y) ⟨hx,hy⟩)
  apply hR.congr_of_eventuallyEq_of_mem _ ⟨hx,hy⟩
  have e : ∀ᶠ s : ℂ × ℂ in 𝓝[A ×ˢ D] (x,y), s.1 ∈ U :=
    mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt (hU.mem_nhds hxu))
  filter_upwards [e, self_mem_nhdsWithin] with t ht h
  exact realign _ h.1 ht _ h.2

/-- Glue logarithms on two strips. Their intersection is the product
of the two punctured sets, so the two logs differ by a single constant. -/
theorem strip_log {B : Set ℂ} (h : Nice B) {p : ℂ} (hp : p ∈ B)
    (hother : ∃ q ∈ B, q ≠ p) (f : ℂ × ℂ → ℂ) (hf : Continuous f)
    (hrow : ∀ x ∈ B, x ≠ p → HasLogOn B (fun y => f (x,y)))
    (hcol : ∀ y ∈ B, y ≠ p → HasLogOn B (fun x => f (x,y))) :
    HasLogOn ((B ×ˢ B) \ {(p,p)}) f := by
  classical
  obtain ⟨b,hb,hbp⟩ := hother
  let A := B \ {p}
  have hbA : b ∈ A := ⟨hb,hbp⟩
  have hA : A ⊆ B := diff_subset
  have restrict {g : ℂ → ℂ} (hh : HasLogOn B g) : HasLogOn A g := by
    obtain ⟨l, lc, le⟩ := hh
    exact ⟨l, lc.mono hA, fun x hx => le x (hA hx)⟩
  obtain ⟨L, Lc, Le⟩ := stripLift (A := A) h.compact h.paths.isConnected.isPreconnected hf
    (fun x hx => hrow x hx.1 hx.2) b hb (restrict (hcol b hb hbp))
  obtain ⟨U, Uc, Ue⟩ := stripLift (A := A) h.compact h.paths.isConnected.isPreconnected
    (hf.comp continuous_swap) (fun y hy => hcol y hy.1 hy.2) b hb (restrict (hrow b hb hbp))
  let R : ℂ × ℂ → ℂ := fun t => U t.swap
  have Rc : ContinuousOn R (B ×ˢ A) :=
    Uc.comp' continuous_swap.continuousOn (fun t ht => ⟨ht.2,ht.1⟩)
  have Re (t : ℂ × ℂ) (ht : t ∈ B ×ˢ A) : Complex.exp (R t) = f t :=
    Ue t.swap ⟨ht.2,ht.1⟩
  let d := fun t => L t - R t
  have dc : ContinuousOn d (A ×ˢ A) :=
    (Lc.mono (fun t ht => ⟨ht.1,hA ht.2⟩)).sub (Rc.mono fun t ht => ⟨hA ht.1,ht.2⟩)
  have de (t : ℂ × ℂ) (ht : t ∈ A ×ˢ A) : Complex.exp (d t) = 1 :=
    Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
      ((Le _ ⟨ht.1,hA ht.2⟩).trans (Re _ ⟨hA ht.1,ht.2⟩).symm)
  have disc : d '' (A ×ˢ A) ⊆ Complex.exp ⁻¹' {1} := by
    rintro _ ⟨t,ht,rfl⟩
    exact de t ht
  have hpa : IsPreconnected A := h.punct p hp
  have const (t : ℂ × ℂ) (ht : t ∈ A ×ˢ A) : d t = d (b,b) :=
    (Set.countable_singleton (1 : ℂ)).preimage_cexp.isTotallyDisconnected _ disc
      ((hpa.prod hpa).image d dc) (mem_image_of_mem d ht) (mem_image_of_mem d ⟨hbA,hbA⟩)
  let g := fun t : ℂ × ℂ => if t.1 = p then R t + d (b,b) else L t
  have gl (t : ℂ × ℂ) (ht : t ∈ A ×ˢ B) : g t = L t := if_neg ht.1.2
  have gr (t : ℂ × ℂ) (ht : t ∈ B ×ˢ A) : g t = R t + d (b,b) := by
    by_cases he : t.1 = p
    · exact if_pos he
    · rw [gl t ⟨⟨ht.1,he⟩,hA ht.2⟩, ← const t ⟨⟨ht.1,he⟩,ht.2⟩]
      unfold d
      ring
  let D := (B ×ˢ B) \ {(p,p)}
  have dichot (t : ℂ × ℂ) (ht : t ∈ D) : t ∈ A ×ˢ B ∨ t ∈ B ×ˢ A := by
    by_cases e : t.1 = p
    · exact Or.inr ⟨ht.1.1,ht.1.2,fun e' => ht.2 (mem_singleton_iff.mpr (Prod.ext e e'))⟩
    · exact Or.inl ⟨⟨ht.1.1,e⟩,ht.1.2⟩
  refine ⟨g, ?_, ?_⟩
  · intro t ht
    rcases dichot t ht with hl | hr
    · apply ((Lc.congr (g := g) (fun t ht => gl t ht)) t hl).mono_of_mem_nhdsWithin
      have hn : ∀ᶠ s : ℂ × ℂ in 𝓝[D] t, s.1 ≠ p :=
        mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds hl.1.2))
      filter_upwards [hn, self_mem_nhdsWithin] with s hs hs'
      exact ⟨⟨hs'.1.1,hs⟩,hs'.1.2⟩
    · have c : ContinuousOn g (B ×ˢ A) :=
        (Rc.add (continuousOn_const (c := d (b,b)))).congr (fun t ht => gr t ht)
      apply (c t hr).mono_of_mem_nhdsWithin
      have hn : ∀ᶠ s : ℂ × ℂ in 𝓝[D] t, s.2 ≠ p :=
        mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds hr.2.2))
      filter_upwards [hn, self_mem_nhdsWithin] with s hs hs'
      exact ⟨hs'.1.1,hs'.1.2,hs⟩
  · intro t ht
    rcases dichot t ht with hl | hr
    · rw [gl _ hl, Le _ hl]
    · rw [gr _ hr, Complex.exp_add, Re _ hr, de (b,b) ⟨hbA,hbA⟩, mul_one]

end Tri

end

/-! ## Tri.Finish -/

/-! Finish the argument for arbitrary compact path-connected sets
that remain connected on deletion of one point. -/
noncomputable section
open Set Complex
namespace Tri
variable {B P : Set ℂ} {a b c : ℂ}

lemma Miss.logs (h : Miss B P a b c) (nice : Nice B) (sub : P ⊆ B) (tr : Three P)
    (nd : ¬ AnyDom B P a b c) : Logs B P a b c := by
  intro p hp
  obtain ⟨q,hq,hqp,_⟩ := tr.fresh p p
  refine strip_log nice (sub hp) ⟨q,sub hq,hqp⟩ (fun s => F a b c p s.1 s.2)
    (by unfold F; fun_prop) (h.slice nice sub tr (fun hc => nd (.inl hc)) hp) ?_
  intro y hy hn
  have l := h.turn.swap.slice nice sub tr (fun v => nd (.inr (.inr v.swap))) hp y hy hn
  have e : (fun x => F a b c p x y) = (fun x => F a c b p y x) := by
    funext x
    unfold F
    ring
  exact e.symm ▸ l

lemma Miss.someDom (h : Miss B P a b c) (nice : Nice B) (sub : P ⊆ B) (tr : Three P) :
    AnyDom B P a b c := by
  by_contra nd
  exact faces_false sub tr nice.paths.isConnected.isPreconnected (fun p hp => nice.punct p (sub hp)) h.hs
    (h.logs nice sub tr nd) (h.swap.logs nice sub tr (fun d => nd d.swap))
    (h.turn.logs nice sub tr (fun d => nd d.turn.turn))

def Skew (a b c : ℂ) : Prop := a+b+c = 0 ∧ b * star c ≠ star b * c

lemma Skew.turn (s : Skew a b c) : Skew c a b := by
  refine ⟨by linear_combination s.1, ?_⟩
  intro e
  apply s.2
  have ea : a = -b-c := by linear_combination s.1
  rw [ea] at e
  simp only [star_sub, star_neg] at e
  linear_combination e

lemma Skew.nonreal (s : Skew a b c) (hc : c ≠ 0) : -b/c ≠ star (-b/c) := by
  intro he
  rw [star_div₀, star_neg] at he
  have h := (div_eq_div_iff hc (star_ne_zero.mpr hc)).mp he
  apply s.2
  linear_combination -h

lemma dom_contra (h : Miss B P a b c) (nice : Nice B) (sub : P ⊆ B) (tr : Three P)
    (skew : Skew a b c) (d : Dominant B P a b c)
    (dc : AnyDom B P (star a) (star b) (star c)) : False := by
  obtain ⟨p,hp,q,hq,_,_,hpq,_⟩ := tr
  have k := d p hp
  rcases dc with other | other | other
  · have ht := k.1.1
    have hs : MapsTo (sim p (star (-b/c))) (fill B \ {p}) (omega B) := by
      rw [star_div₀, star_neg]
      exact (other p hp).1.1
    have hne : (omega B).Nonempty :=
      ⟨_,ht (show q ∈ fill B \ {p} from ⟨Or.inl (sub hq),hpq.symm⟩)⟩
    exact index_rotate (sub hp) (omega_open nice) hne (fill_punct nice (sub hp))
      (div_ne_zero (neg_ne_zero.mpr h.hb) h.hc) (skew.nonreal h.hc)
      ht hs (boundary_log nice (sub hp))
  · have hca : ‖c‖ < ‖a‖ := by simpa only [norm_star] using (other p hp).1.2
    exact (lt_asymm k.2.2 hca)
  · have hcb : ‖c‖ < ‖b‖ := by simpa only [norm_star] using (other p hp).2.2
    exact (lt_asymm k.1.2 hcb)

/-- No three marked points can all fail in both orientations. -/
theorem hit_either (nice : Nice B) (sub : P ⊆ B) (tr : Three P)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (skew : Skew a b c) :
    Hit B P a b c ∨ Hit B P (star a) (star b) (star c) := by
  by_contra! hn
  have h : Miss B P a b c := ⟨ha,hb,hc,skew.1,hn.1⟩
  have h' : Miss B P (star a) (star b) (star c) :=
    ⟨star_ne_zero.mpr ha,star_ne_zero.mpr hb,star_ne_zero.mpr hc,
      by rw [← star_add, ← star_add,skew.1, star_zero],hn.2⟩
  have dc := h'.someDom nice sub tr
  rcases h.someDom nice sub tr with d|d|d
  · exact dom_contra h nice sub tr skew d dc
  · exact dom_contra h.turn.turn nice sub tr skew.turn.turn d dc.turn.turn
  · exact dom_contra h.turn nice sub tr skew.turn d dc.turn

end Tri

end

/-! ## Tri.Jordan -/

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

end

/-! ## Tri.Cusp -/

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

end

/-! ## Tri.Sharp -/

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

end

/-! ## Tri.Normalized -/

/-!
The normalized triangle has vertices 0, 1, t with t non-real.
Each mark is allowed in any of the three vertex roles.
-/
noncomputable section
open Set Complex
namespace Tri
variable {B P : Set ℂ} {t x y z : ℂ}

def Vertex (B : Set ℂ) (t p : ℂ) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (p = x ∨ p = y ∨ p = z) ∧ (z = x + t * (y-x) ∨ z = x + star t * (y-x))

def exceptions (B : Set ℂ) (t : ℂ) : Set ℂ := {p | p ∈ B ∧ ¬ Vertex B t p}

private lemma nonreal_ne (ht : t ≠ star t) : t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · rintro rfl
    simp at ht
  · rintro rfl
    simp at ht

private lemma zeros :
    F (1-t) t (-1) x y z = 0 ↔ z = x + t*(y-x) := by
  unfold F
  constructor <;> intro e <;> linear_combination -e

private lemma distinct (ht : t ≠ star t) (hne : ¬ (x = y ∧ y = z))
    (he : z = x + t * (y-x)) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨h0,h1⟩ := nonreal_ne ht
  have hxy : x ≠ y := by
    rintro rfl
    exact hne ⟨rfl,by simpa using he.symm⟩
  refine ⟨hxy,?_,?_⟩
  · intro h
    apply mul_ne_zero h0 (sub_ne_zero.mpr hxy.symm)
    linear_combination -he - h
  · intro h
    apply mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr hxy.symm)
    linear_combination -he - h

theorem hit_iff (ht : t ≠ star t) :
    (Hit B P (1-t) t (-1) ∨ Hit B P (1-star t) (star t) (-1)) ↔
    ∃ p ∈ P, Vertex B t p := by
  constructor
  · have one {s : ℂ} (hs : s ≠ star s) (h : s = t ∨ s = star t)
        (m : Hit B P (1-s) s (-1)) : ∃ p ∈ P, Vertex B t p := by
      obtain ⟨x,hx,y,hy,z,hz,hP,hne,eq⟩ := m
      have he := zeros.mp eq
      obtain ⟨hxy,hxz,hyz⟩ := distinct hs hne he
      have hor : z = x + t * (y-x) ∨ z = x + star t * (y-x) :=
        by
          rcases h with e|e
          · exact Or.inl (by rw [← e]; exact he)
          · exact Or.inr (by rw [← e]; exact he)
      rcases hP with hP|hP|hP
      · exact ⟨x,hP,x,hx,y,hy,z,hz,hxy,hxz,hyz,.inl rfl,hor⟩
      · exact ⟨y,hP,x,hx,y,hy,z,hz,hxy,hxz,hyz,.inr (.inl rfl),hor⟩
      · exact ⟨z,hP,x,hx,y,hy,z,hz,hxy,hxz,hyz,.inr (.inr rfl),hor⟩
    exact fun h => h.elim (one ht (.inl rfl))
      (one (by rw [star_star]; exact ht.symm) (.inr rfl))
  · rintro ⟨p,hp,x,hx,y,hy,z,hz,hxy,_,_,hP,hor⟩
    have hmem : x ∈ P ∨ y ∈ P ∨ z ∈ P := by
      rcases hP with rfl|rfl|rfl <;> simp [hp]
    rcases hor with e|e
    · exact .inl ⟨x,hx,y,hy,z,hz,hmem,fun h => hxy h.1,zeros.mpr e⟩
    · exact .inr ⟨x,hx,y,hy,z,hz,hmem,fun h => hxy h.1,zeros.mpr e⟩

theorem marked (nice : Nice B) (ht : t ≠ star t) (sub : P ⊆ B) (tr : Three P) :
    ∃ p ∈ P, Vertex B t p := by
  obtain ⟨h0,h1⟩ := nonreal_ne ht
  have s : Skew (1-t) t (-1) := by
    refine ⟨by ring, ?_⟩
    simpa using ht
  have he := hit_either nice sub tr (sub_ne_zero.mpr h1.symm) h0 (by simp) s
  rw [star_sub, star_one, star_neg, star_one] at he
  exact (hit_iff ht).mp he

theorem at_most_two (nice : Nice B) (ht : t ≠ star t) :
    (exceptions B t).encard ≤ 2 := by
  by_contra! h
  have h1 : 1 < (exceptions B t).encard := lt_trans (by norm_num) h
  obtain ⟨p,q,hp,hq,hpq⟩ := one_lt_encard_iff.mp h1
  have sub : exceptions B t ⊆ {p,q} := by
    intro r hr
    by_contra hn
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    obtain ⟨w,hw,hwv⟩ := marked nice ht (P := exceptions B t) (fun _ hz => hz.1)
      ⟨p,hp,q,hq,r,hr,hpq,Ne.symm hn.1,Ne.symm hn.2⟩
    exact hw.2 hwv
  exact h.not_ge ((encard_mono sub).trans_eq (encard_pair hpq))

theorem attainable (ht : t ≠ star t) :
    ∃ B : Set ℂ, Jordan B ∧ exceptions B t = {1,-1} := by
  obtain ⟨h,h1,hm,hd,hr⟩ := sharp t ht
  have hj := Jordan.chart h
  have sub : ({1,-1} : Set ℂ) ⊆ exceptions (J h) t := by
    intro p hp
    refine ⟨?_,fun hv => ((hit_iff ht).mpr ⟨p,hp,hv⟩).elim hd hr⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl|rfl
    · exact h1
    · exact hm
  have bd := at_most_two hj.nice ht
  have le : (exceptions (J h) t).encard ≤ ({1,-1} : Set ℂ).encard := by
    rwa [encard_pair (by norm_num : (1 : ℂ) ≠ -1)]
  exact ⟨J h,hj,((finite_singleton _).insert _ |>.eq_of_subset_of_encard_le sub le).symm⟩

end Tri

end

/-! ## Tri.MetricShape -/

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

end

/-! ## Triangle -/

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

end

/-! ## Audit -/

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
