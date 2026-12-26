import Tri.Propagation
import Tri.Strips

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
