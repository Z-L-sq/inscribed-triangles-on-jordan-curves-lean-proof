import Tri.IndexNest
import Tri.Faces
import Tri.IndexRotate
import Tri.BoundaryLog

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
