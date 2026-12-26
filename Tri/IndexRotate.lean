import Tri.Rotate
import Tri.IndexBase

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
