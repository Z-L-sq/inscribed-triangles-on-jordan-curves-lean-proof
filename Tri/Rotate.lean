import Tri.Base
import Mathlib.Topology.Separation.Lemmas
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
