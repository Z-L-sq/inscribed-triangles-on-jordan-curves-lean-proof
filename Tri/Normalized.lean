import Tri.Finish
import Tri.Jordan
import Tri.Sharp
import Mathlib.Data.Set.Card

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
