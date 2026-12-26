import Tri.IndexBase
import Tri.ExpCover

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
