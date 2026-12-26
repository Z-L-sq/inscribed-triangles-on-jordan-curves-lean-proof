import Tri.Base
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination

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
