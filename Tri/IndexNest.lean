import Tri.IndexBase
import Tri.IndexOpen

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
