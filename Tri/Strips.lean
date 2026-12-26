import Tri.Faces
import Tri.IndexBase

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
