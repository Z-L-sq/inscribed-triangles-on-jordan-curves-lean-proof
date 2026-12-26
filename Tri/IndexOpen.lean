import Tri.IndexBase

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
