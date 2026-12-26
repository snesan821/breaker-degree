import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Union

/-! The independence polynomial of a finite graph and the choice of one update that keeps every
subfamily positive. The method is due to Chen, Chen and Yang (arXiv:2608.20644). -/
namespace Hood
open Finset
noncomputable section
open Classical

structure Net (V : Type) where
  near : V → Finset V
  self : ∀ v, v ∈ near v
  symm : ∀ ⦃u v⦄, u ∈ near v → v ∈ near u

namespace Net
variable {V : Type} [DecidableEq V] (G : Net V)
def Indep (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → b ∉ G.near a

def weight (p : V → ℝ) (I : Finset V) :=
  if G.Indep I then ∏ v ∈ I, -p v else (0 : ℝ)

def Q (p : V → ℝ) (S : Finset V) := ∑ I ∈ S.powerset, G.weight p I
def Safe (p : V → ℝ) (S : Finset V) := (∀ v, 0 ≤ p v) ∧ ∀ T ⊆ S, 0 < G.Q p T
def Local (p q : V → ℝ) :=
  ∀ x y, p x ≠ q x → p y ≠ q y → x ∈ G.near y
end Net
end
end Hood

namespace Hood.Net
open Finset
noncomputable section
open Classical
variable {V : Type} [DecidableEq V] (G : Net V)
  {S T I : Finset V} {p q : V → ℝ} {v : V}

lemma weight_insert (h : v ∉ I) (hi : ∀ x ∈ I, x ∉ G.near v) :
    G.weight p (insert v I) = -p v * G.weight p I := by
  have eq : G.Indep (insert v I) ↔ G.Indep I := by
    constructor
    · exact fun k _ ha _ hb ab => k _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb) ab
    · intro k a ha b hb ab
      rcases mem_insert.mp ha with rfl|ia <;> rcases mem_insert.mp hb with rfl|ib
      · exact (ab rfl).elim
      · exact hi _ ib
      · exact fun hh => hi _ ia (G.symm hh)
      · exact k _ ia _ ib ab
  simp only [weight,eq,prod_insert h]
  split <;> simp

omit [DecidableEq V] in
lemma Q_empty (p : V → ℝ) : G.Q p ∅ = 1 := by simp [Q,weight,Indep]

omit [DecidableEq V] in
lemma Q_agree (h : ∀ v ∈ S, p v = q v) : G.Q p S = G.Q q S := by
  apply sum_congr rfl
  intro I hi
  unfold weight
  split
  · exact prod_congr rfl (fun i k => congrArg Neg.neg (h _ (mem_powerset.mp hi k)))
  · rfl

lemma Q_add (p : V → ℝ) (h : v ∉ S) :
    G.Q p (insert v S) = G.Q p S - p v * G.Q p (S \ G.near v) := by
  have hd : Disjoint S.powerset (S.powerset.image (insert v)) := by
    apply disjoint_left.mpr
    intro t ht hh
    obtain ⟨u,_,rfl⟩ := mem_image.mp hh
    exact h (mem_powerset.mp ht (mem_insert_self _ _))
  have inj : Set.InjOn (insert v) (S.powerset : Set (Finset V)) := by
    intro a ha b hb eq
    have na : v ∉ a := fun k => h (mem_powerset.mp ha k)
    have nb : v ∉ b := fun k => h (mem_powerset.mp hb k)
    simpa [na,nb] using congrArg (fun t : Finset V => t.erase v) eq
  unfold Q
  rw [powerset_insert,sum_union hd,sum_image inj,sub_eq_add_neg,← neg_mul]
  congr 1
  have sub : (S \ G.near v).powerset ⊆ S.powerset :=
    fun _ hit => mem_powerset.mpr (Subset.trans (mem_powerset.mp hit) sdiff_subset)
  rw [← sum_subset sub,mul_sum]
  · apply sum_congr rfl
    intro I hi
    exact G.weight_insert (fun k => h (mem_powerset.mp (sub hi) k))
      (fun _ hx => (mem_sdiff.mp (mem_powerset.mp hi hx)).2)
  · intro I hi hn
    have no : ¬G.Indep (insert v I) := by
      intro hok
      apply hn
      apply mem_powerset.mpr
      intro x hx
      have hs := mem_powerset.mp hi hx
      exact mem_sdiff.mpr ⟨hs,hok _ (mem_insert_self _ _) _ (mem_insert_of_mem hx)
        (fun k => h (k.symm ▸ hs))⟩
    simp [weight,no]

variable {G}

omit [DecidableEq V] in
lemma Safe.inside (h : G.Safe p S) (hs : T ⊆ S) : G.Safe p T :=
  ⟨h.1,fun _ k => h.2 _ (Subset.trans k hs)⟩

lemma Safe.small (h : G.Safe p S) (hv : v ∈ S) : p v < 1 := by
  have pos := h.2 (insert v ∅) (insert_subset hv (empty_subset _))
  rw [G.Q_add p (notMem_empty _),empty_sdiff,G.Q_empty] at pos
  linarith

end
end Hood.Net

namespace Hood.Net
open Finset
noncomputable section
open Classical
variable {V J : Type} [DecidableEq V] {G : Net V} {S : Finset V} {p q : V → ℝ}

/-- The changed coordinates occur together in a clique. After deleting a
    closed neighborhood of any one of them, all remaining coordinates agree. -/
lemma Local.mix (h : G.Local p q) (t : ℝ) (S : Finset V) :
    G.Q (fun v => (1-t)*p v + t*q v) S = (1-t)*G.Q p S + t*G.Q q S := by
  by_cases hd : ∀ v ∈ S, p v = q v
  · rw [← G.Q_agree hd, G.Q_agree (p:=fun v => (1-t)*p v+t*q v) (q:=p)
      (fun v hv => by rw [← hd _ hv]; ring)]
    ring
  push Not at hd
  obtain ⟨v,hv,ne⟩ := hd
  have eq : ∀ i ∈ S.erase v \ G.near v, p i = q i := by
    intro i hi
    by_contra hn
    exact (mem_sdiff.mp hi).2 (h _ _ hn ne)
  have eq' : ∀ i ∈ S.erase v \ G.near v, (1-t)*p i + t*q i = p i :=
    fun i hi => by rw [← eq _ hi]; ring
  conv_lhs => rw [← insert_erase hv,G.Q_add _ (notMem_erase _ _)]
  conv_rhs => rw [← insert_erase hv,G.Q_add _ (notMem_erase _ _),G.Q_add _ (notMem_erase _ _)]
  rw [G.Q_agree eq',← G.Q_agree eq,h.mix t (S.erase v)]
  ring
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hv

end
end Hood.Net

namespace Hood.Net
open Finset
noncomputable section
open Classical
variable {V J : Type} [DecidableEq V] {G : Net V} {S T : Finset V} {p q : V → ℝ}

lemma decreases {S : Finset V} (hn : ∀ v, 0 ≤ p v)
    (pos : ∀ T ⊆ S, 0 ≤ G.Q p T) (sub : T ⊆ S) : G.Q p S ≤ G.Q p T := by
  by_cases eq : S ⊆ T
  · rw [Subset.antisymm sub eq]
  obtain ⟨v,hv,nt⟩ := not_subset.mp eq
  have le := decreases (S:=S.erase v) hn
    (fun U hu => pos U (Subset.trans hu (erase_subset _ _))) (fun _ k => mem_erase.mpr ⟨fun he => nt (he ▸ k),sub k⟩)
  have hx := mul_nonneg (hn v)
    (pos (S.erase v \ G.near v) (Subset.trans sdiff_subset (erase_subset _ _)))
  calc
    _ = G.Q p (insert v (S.erase v)) := by rw [insert_erase hv]
    _ ≤ _ := by rw [G.Q_add _ (notMem_erase _ _)]; exact (sub_le_self _ hx).trans le
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hv

lemma preserve (h : G.Safe p S) (nq : ∀ v, 0 ≤ q v)
    (locality : G.Local p q) (all : 0 < G.Q q S) : G.Safe q S := by
  refine ⟨nq,?_⟩
  intro U hu
  by_contra! bad
  have hs : S.powerset.Nonempty := ⟨U,mem_powerset.mpr hu⟩
  obtain ⟨T,ht,low⟩ := S.powerset.exists_min_image (fun A => G.Q q A / G.Q p A) hs
  let r := G.Q q T / G.Q p T
  have rle : r ≤ 0 := (low U (mem_powerset.mpr hu)).trans
    (div_nonpos_of_nonpos_of_nonneg bad (h.2 _ hu).le)
  let t := 1 / (1-r)
  have pos : 0 < 1-r := by linarith
  have tp : 0 < t := one_div_pos.mpr pos
  have tr : t * (1-r) = 1 := div_mul_cancel₀ _ pos.ne'
  have nt : 0 ≤ 1-t := by nlinarith [mul_nonpos_of_nonneg_of_nonpos tp.le rle]
  let z : V → ℝ := fun v => (1-t)*p v + t*q v
  have zn : ∀ v, 0 ≤ z v := fun v => add_nonneg (mul_nonneg nt (h.1 v)) (mul_nonneg tp.le (nq v))
  have val : ∀ A, G.Q z A = t*(G.Q q A - r*G.Q p A) := by
    intro A
    unfold z
    rw [locality.mix]
    have hh : 1-t = -(t*r) := by linarith
    rw [hh]; ring
  have nn : ∀ A ⊆ S, 0 ≤ G.Q z A := by
    intro A ha
    rw [val]
    exact mul_nonneg tp.le (sub_nonneg.mpr ((le_div_iff₀ (h.2 _ ha)).mp (low A (mem_powerset.mpr ha))))
  have sub := mem_powerset.mp ht
  have zero : G.Q z T = 0 := by
    rw [val,show r * G.Q p T = G.Q q T from div_mul_cancel₀ _ (h.2 T sub).ne',sub_self,mul_zero]
  have whole : 0 < G.Q z S := by
    unfold z
    rw [locality.mix]
    exact add_pos_of_nonneg_of_pos (mul_nonneg nt (h.2 S Subset.rfl).le) (mul_pos tp all)
  exact (whole.trans_le (decreases zn nn sub)).ne zero.symm

end
end Hood.Net

namespace Hood.Net
open Finset
noncomputable section
open Classical
variable {V : Type} [DecidableEq V] (G : Net V) {p : ℝ}

lemma start_bound (pn : 0 ≤ p) (small : ∀ v, 4*p*((G.near v).card : ℝ) ≤ 1)
    (S : Finset V) : 0 < G.Q (fun _ => p) S ∧
    ∀ T ⊆ S, (1 - 2*p*((S.card:ℝ)-T.card)) * G.Q (fun _ => p) T ≤ G.Q (fun _ => p) S := by
  let Q := G.Q (fun _ => p)
  have step : ∀ v ∈ S, 0 < Q (S.erase v) ∧ (1-2*p)*Q (S.erase v) ≤ Q S := by
    intro v hv
    obtain ⟨pos,all⟩ := start_bound pn small (S.erase v)
    let A := S.erase v
    let B := A \ G.near v
    have hB := all B sdiff_subset
    have le := card_le_card_sdiff_add_card (s:=A) (t:=G.near v)
    have sz : (A.card:ℝ) - B.card ≤ (G.near v).card := by
      rw [sub_le_iff_le_add']
      exact_mod_cast le
    have hi := mul_le_mul_of_nonneg_left sz (show 0 ≤ 4*p by positivity)
    have hh := small v
    have diff : 1/2 ≤ 1 - 2*p*((A.card:ℝ)-B.card) := by linarith
    change (1 - 2*p*((A.card:ℝ)-B.card))* Q B ≤ Q A at hB
    change 0 < Q A at pos
    have half : Q B ≤ 2 * Q A := by
      by_cases h : 0 ≤ Q B
      · linarith [mul_le_mul_of_nonneg_right diff h]
      · linarith
    have eq : Q S = Q A - p * Q B := by
      simpa [Q,A,B,insert_erase hv] using G.Q_add (fun _ => p) (notMem_erase v S)
    refine ⟨pos,?_⟩
    change (1-2*p)*Q A ≤ Q S
    rw [eq]
    linarith [mul_le_mul_of_nonneg_left half pn]
  have one : ∀ _v : V, 0 < 1-2*p := by
    intro v
    have h : (1:ℝ) ≤ (G.near v).card := by exact_mod_cast card_pos.mpr ⟨v,G.self v⟩
    linarith [small v,mul_le_mul_of_nonneg_left h pn]
  have pos : 0 < Q S := by
    rcases S.eq_empty_or_nonempty with he|⟨v,hv⟩
    · subst S; simp [Q,G.Q_empty]
    exact (mul_pos (one v) (step v hv).1).trans_le (step v hv).2
  refine ⟨pos,?_⟩
  intro T sub
  by_cases h : S ⊆ T
  · rw [Subset.antisymm sub h]; simp
  obtain ⟨v,hv,hnot⟩ := not_subset.mp h
  have st : T ⊆ S.erase v := fun _ k => mem_erase.mpr ⟨fun e => hnot (e ▸ k),sub k⟩
  have earlier := (start_bound pn small (S.erase v)).2 T st
  have diff : (S.card:ℝ) = (S.erase v).card + (1:ℝ) := by
    exact_mod_cast (card_erase_add_one hv).symm
  have le : (T.card:ℝ) ≤ (S.erase v).card := by exact_mod_cast card_le_card st
  change (1-2*p*((S.card:ℝ)-T.card)) * Q T ≤ Q S
  by_cases ht : 0 ≤ Q T
  · apply le_trans _ (step v hv).2
    apply le_trans _ (mul_le_mul_of_nonneg_left earlier (one v).le)
    conv_rhs => rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht
    rw [diff]
    nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr le)]
  · have tp : 0 < Q T := (start_bound pn small T).1
    exact (ht tp.le).elim
termination_by S.card
decreasing_by all_goals first | exact card_erase_lt_of_mem hv | exact (card_le_card st).trans_lt (card_erase_lt_of_mem hv)
lemma initial (pn : 0 ≤ p) (small : ∀ v, 4*p*((G.near v).card : ℝ) ≤ 1)
    (S : Finset V) : G.Safe (fun _ => p) S :=
  ⟨fun _ => pn,fun T _ => (G.start_bound pn small T).1⟩
end
end Hood.Net

namespace Hood.Net
open Finset
noncomputable section
open Classical
variable {V J : Type} [DecidableEq V] {G : Net V} {S : Finset V} {p q : V → ℝ}

lemma weighted {S : Finset V} (h : G.Safe p S) (U : Finset J) (w : J → ℝ) (y : J → V → ℝ)
    (loc : ∀ j ∈ U, ∀ k ∈ U, ∀ v z, p v ≠ y j v → p z ≠ y k z → v ∈ G.near z)
    (mean : ∀ v, ∑ j ∈ U, w j * y j v ≤ (∑ j ∈ U, w j) * p v) :
    (∑ j ∈ U, w j) * G.Q p S ≤ ∑ j ∈ U, w j * G.Q (y j) S := by
  by_cases hd : ∀ v ∈ S, ∀ j ∈ U, p v = y j v
  · have eq : ∀ j ∈ U, G.Q (y j) S = G.Q p S :=
      fun j hj => G.Q_agree (fun v hv => (hd v hv j hj).symm)
    rw [sum_mul]; exact (sum_congr rfl (fun j hj => by rw [eq j hj])).le
  push Not at hd
  obtain ⟨v,hv,k,hk,ne⟩ := hd
  let B := S.erase v \ G.near v
  have eq : ∀ j ∈ U, G.Q (y j) B = G.Q p B := by
    intro j hj
    apply G.Q_agree
    intro i hi
    by_contra hn
    exact (mem_sdiff.mp hi).2 (loc j hj k hk _ _ (Ne.symm hn) ne)
  have lower := weighted (S:=S.erase v) (h.inside (erase_subset v S)) U w y loc mean
  have upper := mul_le_mul_of_nonneg_right (mean v)
    (h.2 B (Subset.trans sdiff_subset (erase_subset v S))).le
  have step : ∀ j ∈ U, G.Q (y j) S = G.Q (y j) (S.erase v) - y j v * G.Q p B := by
    intro j hj
    calc
      _ = G.Q (y j) (insert v (S.erase v)) := by rw [insert_erase hv]
      _ = _ := by rw [G.Q_add _ (notMem_erase _ _),eq j hj]
  rw [sum_congr rfl (show ∀ j ∈ U, w j * G.Q (y j) S =
      w j * G.Q (y j) (S.erase v) - w j * y j v * G.Q p B from
       fun j hj => by rw [step j hj,mul_sub,mul_assoc (w j) (y j v)]),sum_sub_distrib,← sum_mul]
  conv_lhs => rw [← insert_erase hv,G.Q_add _ (notMem_erase _ _),mul_sub,← mul_assoc]
  exact sub_le_sub lower upper
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hv


lemma select (h : G.Safe p S) (U : Finset J) (w : J → ℝ) (y : J → V → ℝ)
    (wn : ∀ j ∈ U, 0 ≤ w j) (total : ∑ j ∈ U, w j = 1)
    (nn : ∀ j ∈ U, ∀ v, 0 ≤ y j v)
    (loc : ∀ j ∈ U, ∀ k ∈ U, ∀ v z, p v ≠ y j v → p z ≠ y k z → v ∈ G.near z)
    (mean : ∀ v, ∑ j ∈ U, w j * y j v ≤ p v) :
    ∃ j ∈ U, G.Safe (y j) S := by
  have low := weighted h U w y loc (fun v => by rw [total,one_mul]; exact mean v)
  rw [total,one_mul] at low
  by_contra! no
  have le : ∑ j ∈ U, w j * G.Q (y j) S ≤ 0 := by
    apply sum_nonpos
    intro j hj
    apply mul_nonpos_of_nonneg_of_nonpos (wn _ hj)
    exact le_of_not_gt fun a => no j hj (preserve h (nn j hj) (loc j hj j hj) a)
  exact (not_le.mpr (h.2 _ Subset.rfl)) (low.trans le)
end
end Hood.Net

namespace Hood
open Finset Real
noncomputable section
open Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] {F : Finset E}

lemma Net.lower {G : Net V} {p q : V → ℝ} {S : Finset V}
    (ok : G.Safe p S) (nn : ∀ v, 0 ≤ q v) (bound : ∀ v, q v ≤ p v) :
    G.Safe q S := by
  let adjust := fun (T : Finset V) (v : V) => if v ∈ T then q v else p v
  have safe : ∀ T, G.Safe (adjust T) S := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa [adjust] using ok
    | @insert v T notin ih =>
      let z := adjust (insert v T)
      have zv : ∀ i, adjust T i ≠ z i → i = v := by
        intro i ne
        by_contra dif
        exact ne (by simp [z,adjust,dif])
      have loc : G.Local (adjust T) z := by
        intro i j hi hj
        rw [zv i hi,zv j hj]
        exact G.self _
      have hz : ∀ i, 0 ≤ z i := by
        intro i
        unfold z adjust
        split
        · exact nn i
        · exact ok.1 i
      have le : ∀ i, z i ≤ adjust T i := by
        intro i
        by_cases h : i = v
        · simpa [h,z,adjust,notin] using bound v
        · simp [z,adjust,h]
      obtain ⟨_,_,done⟩ := Net.select ih ({()} : Finset Unit) (fun _ => 1)
        (fun _ => z) (by simp) (by simp) (fun _ _ => hz)
        (fun _ _ _ _ => loc) (by simpa using le)
      exact done
  refine ⟨nn,fun T sub => ?_⟩
  rw [G.Q_agree (q:=adjust S) (fun i hi => by simp [adjust,sub hi])]
  exact (safe S).2 T sub

lemma exp_budget {s b t : ℝ} (h : b ≤ s+t) :
    (1-t)*exp b ≤ exp s := by
  calc
    _ ≤ exp (-t) * exp b := mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp (-t)]) (exp_pos b).le
    _ = exp (-t+b) := (exp_add _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith)

omit [DecidableEq E] in
lemma Net.support_select {G : Net V} {S : Finset V} {p : V → ℝ}
    (h : G.Safe p S) (w : E → ℝ) (y : E → V → ℝ)
    (wn : ∀ j ∈ F, 0 ≤ w j) (total : ∑ j ∈ F, w j = 1)
    (nn : ∀ j ∈ F, ∀ v, 0 ≤ y j v)
    (loc : ∀ j ∈ F, 0 < w j → ∀ k ∈ F, 0 < w k →
        ∀ v z, p v ≠ y j v → p z ≠ y k z → v ∈ G.near z)
    (mean : ∀ v, ∑ j ∈ F, w j * y j v ≤ p v) :
    ∃ j ∈ F, G.Safe (y j) S := by
  let L := F.filter (fun j => 0 < w j)
  have ss : L ⊆ F := filter_subset _ _
  have wn' : ∀ j ∈ F, j ∉ L → w j = 0 := fun j hj hl =>
    le_antisymm (le_of_not_gt fun c => hl (mem_filter.mpr ⟨hj,c⟩)) (wn j hj)
  have ts : ∑ j ∈ L, w j = 1 := (sum_subset ss wn').trans total
  have avg : ∀ v, ∑ j ∈ L, w j * y j v ≤ p v := by
    intro v
    rw [sum_subset ss (fun j hj hn => by rw [wn' j hj hn,zero_mul])]
    exact mean v
  obtain ⟨j,hj,ok⟩ := Net.select h L w y (fun j hj => wn j (ss hj)) ts
    (fun j hj => nn j (ss hj))
    (fun j hj k hk => loc j (ss hj) (mem_filter.mp hj).2 k (ss hk) (mem_filter.mp hk).2) avg
  exact ⟨j,ss hj,ok⟩

end
end Hood
