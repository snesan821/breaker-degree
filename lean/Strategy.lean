import Shares
namespace Hood
open Finset Real
noncomputable section
open Classical

variable {V E : Type} [DecidableEq V] [DecidableEq E] {n : ℕ}
  {F : Finset E} {x z : E} {v : V} {Y : V → ℝ} {a r B : ℝ} {U : Finset V}

namespace Watch
variable (G : Watch V E n)

/-- The weight exp(charge - B) of a live set, zero for a blocked one. -/
def danger (r a B : ℝ) (F : Finset E) (Y : V → ℝ) (U : Finset V) (v : V) :=
  if v ∈ U then exp (G.bill r a F Y v - B) else 0

/-- Weights after Maker takes x and proposal z is followed. -/
def proposed (r a B : ℝ) (F : Finset E) (Y : V → ℝ) (U : Finset V) (x z : E) (v : V) :=
  if z ∈ G.left (F.erase x) v then 0
  else G.danger r a B (F.erase x) (G.nextY F Y x) U v

variable {G}

lemma mean_le (h : ∀ v, 0 < Y v) (ha : 0 < a) (hx : x ∈ F) (v : V) :
    ∑ z ∈ F, G.prob F Y x z * G.proposed r a B F Y U x z v ≤ G.danger r a B F Y U v := by
  let L := G.left (F.erase x) v
  have ss : L ⊆ F := Subset.trans inter_subset_left (erase_subset _ _)
  let m := ∑ z ∈ L, G.prob F Y x z
  let P := G.danger r a B (F.erase x) (G.nextY F Y x) U v
  have eq : (∑ z ∈ F, G.prob F Y x z * G.proposed r a B F Y U x z v) = (1-m)*P := by
    have sp := sum_sdiff ss (f:=G.prob F Y x)
    rw [prob_total hx] at sp
    have e : 1-m = ∑ z ∈ F \ L, G.prob F Y x z := (eq_sub_of_add_eq sp).symm
    rw [e,sum_mul,← sum_subset (sdiff_subset : F \ L ⊆ F)]
    · apply sum_congr rfl
      intro z hz
      exact congrArg (fun t => G.prob F Y x z * t) (ite_eq_right (mem_sdiff.mp hz).2)
    · intro z hz hn
      have hz' : z ∈ L := by_contra fun no => hn (mem_sdiff.mpr ⟨hz,no⟩)
      simp [proposed,show z ∈ G.left (F.erase x) v from hz']
  rw [eq]
  unfold P danger
  split
  · have le := G.bill_le h ha hx r v
    apply exp_budget
    unfold m L
    linarith
  · simp
end Watch
end
end Hood

namespace Hood.Watch
open Finset Real
noncomputable section
open Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] {n : ℕ}
  {G : Watch V E n} {F : Finset E} {x z : E} {v : V}
  {Y : V → ℝ} {a r B : ℝ} {U : Finset V}

lemma located (hz : 0 < G.prob F Y x z)
    (change : G.danger r a B F Y U v ≠ G.proposed r a B F Y U x z v) :
    ∃ u ∈ G.see x, v ∈ G.nb u := by
  by_contra! no
  have out : v ∉ G.see x := fun m => no v m (G.diagonal v)
  have eq : ∀ e ∈ G.pool v, G.mass (G.raise F Y x) e = 0 := by
    intro e he
    apply sum_eq_zero
    intro u hu
    have m : u ∉ G.see x := fun k => no u k (G.share hu ((G.agrees v e).mpr he))
    simp [raise,m]
  have free : z ∉ G.left (F.erase x) v := by
    intro m
    rw [prob_off (mem_erase.mp (mem_inter.mp m).1).1,eq z (mem_inter.mp m).2] at hz
    exact lt_irrefl _ hz
  have same : G.bill r a (F.erase x) (G.nextY F Y x) v = G.bill r a F Y v := by
    have sv : G.nextY F Y x v = Y v := by simp [nextY,raise,out]
    unfold bill
    rw [outside out,sv]
    congr 1
    apply sum_congr rfl
    intro e he
    have me : G.mass (G.nextY F Y x) e = G.mass Y e + G.mass (G.raise F Y x) e :=
      mass_add _
    rw [me,eq _ (mem_inter.mp he).2,add_zero]
  apply change
  rw [proposed,ite_eq_right free,danger,danger,same]

lemma can_choose [Fintype V] (h : ∀ v, 0 < Y v) (ha : 0 < a) (hx : x ∈ F)
    (ok : G.net.Safe (G.danger r a B F Y U) univ) :
    ∃ z ∈ F, G.net.Safe (G.proposed r a B F Y U x z) univ := by
  refine Net.support_select ok (G.prob F Y x) (G.proposed r a B F Y U x)
    (fun _ _ => prob_nn h) (prob_total hx) ?_ ?_ (mean_le h ha hx)
  · intro z _ v
    unfold proposed danger
    split_ifs <;> first | exact le_rfl | positivity
  · intro j _ hj k _ hk v w hv hw
    obtain ⟨u,hu,vu⟩ := located hj hv
    obtain ⟨t,ht,wt⟩ := located hk hw
    exact G.route vu (G.share ht hu) (G.rev wt)
end
end Hood.Watch

namespace Hood
open Finset Real
noncomputable section
open Classical

variable {V E : Type} [DecidableEq V] [DecidableEq E] {n : ℕ}

namespace Watch
variable {G : Watch V E n} {F : Finset E} {a : ℝ}
lemma launch [Fintype V] (hn : 0 < n) (r : ℝ) (ha : 0 < a) (sub : ∀ v, G.pool v ⊆ F) :
    G.net.Safe (G.danger r a (limit n G.D a) F (fun _ => a) univ) univ := by
  have bp : 0 < base n G.D := by unfold base; positivity
  have small : ∀ v, 4 * (base n G.D)⁻¹ * (G.net.near v).card ≤ 1 := by
    intro v
    have bound : ((G.net.near v).card:ℝ) ≤ ((G.D:ℝ)*n+1)^3 := by exact_mod_cast G.volume v
    rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ bp,one_mul]
    exact mul_le_mul_of_nonneg_left bound (by norm_num)
  apply Net.lower (G.net.initial (by positivity) small univ)
  · intro v
    rw [danger,ite_eq_left (mem_univ _)]
    exact (exp_pos _).le
  intro v
  have count : (G.left F v).card = n := by
    rw [left,inter_eq_right.mpr (sub v),G.size]
  have cost : (∑ z ∈ G.left F v, G.mass (fun _ => a) z) ≤ (n:ℝ)*(G.D*a) := by
    apply le_trans (sum_le_sum (g:=fun _ => (G.D:ℝ)*a) ?_)
    · rw [sum_const,nsmul_eq_mul,count]
    · intro z _
      rw [mass,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.rank z) ha.le
  rw [danger,ite_eq_left (mem_univ _),← exp_log bp,← exp_neg,exp_le_exp,
      bill,paid,count,ite_eq_right hn.ne',div_self ha.ne',log_one,limit]
  linarith
end Watch
end
end Hood

namespace Hood
open Finset
open Classical
noncomputable section

variable {E : Type} [DecidableEq E] 

/-- F is the set of points remaining after Maker has taken one.
    Breaker removes exactly one point unless F is empty. -/
def Respond (F H : Finset E) : Prop :=
  (∃ f ∈ F, H = F.erase f) ∨ (F = ∅ ∧ H = ∅)

lemma some_reply (F : Finset E) : ∃ H, Respond F H := by
  rcases F.eq_empty_or_nonempty with a|⟨f,hf⟩
  · exact ⟨∅,.inr ⟨a,rfl⟩⟩
  · exact ⟨_,.inl ⟨_,hf,rfl⟩⟩

/-- A complete winning strategy for the second player. F is free and M
    belongs to Maker. At exhaustion the complement of M belongs to Breaker. -/
inductive Forces (goal : Finset E → Prop) : Finset E → Finset E → Prop
  | done {M} (good : goal M) : Forces goal ∅ M
  | step {F M} (ne : F.Nonempty) (f : E → Finset E)
      (legal : ∀ e ∈ F, Respond (F.erase e) (f e))
      (all : ∀ e ∈ F, Forces goal (f e) (insert e M)) : Forces goal F M

lemma Forces.play {goal : Finset E → Prop} {F M : Finset E} (ne : F.Nonempty)
    (all : ∀ e ∈ F, ∃ H, Respond (F.erase e) H ∧ Forces goal H (insert e M)) : Forces goal F M := by
  let f := fun e => if h : e ∈ F then (all e h).choose else ∅
  have spec : ∀ e ∈ F, Respond (F.erase e) (f e) ∧ Forces goal (f e) (insert e M) := by
    intro e he
    simpa [f,he] using (all e he).choose_spec
  exact .step ne f (fun e h => (spec e h).1) (fun e h => (spec e h).2)


lemma response (F : Finset E) (z : E) :
    ∃ H, Respond F H ∧ H ⊆ F.erase z := by
  by_cases hz : z ∈ F
  · exact ⟨_,.inl ⟨_,hz,rfl⟩,Subset.rfl⟩
  rw [erase_eq_of_notMem hz]
  obtain ⟨H,ok⟩ := some_reply F
  refine ⟨H,ok,?_⟩
  rcases ok with ⟨_,_,rfl⟩|⟨_,rfl⟩
  · exact erase_subset _ _
  · exact empty_subset _

namespace Watch
variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ} (G : Watch V E n)

def live (F M : Finset E) := univ.filter fun v => G.pool v ⊆ F ∪ M

end Watch
end
end Hood

namespace Hood
open Finset
open Classical
noncomputable section

variable {E : Type} [DecidableEq E] 

namespace Watch
variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ} (G : Watch V E n)

structure Ready (r a : ℝ) (F M : Finset E) (Y : V → ℝ) : Prop where
  apart : Disjoint F M
  positive : ∀ v, 0 < Y v
  safe : G.net.Safe (G.danger r a (limit n G.D a) F Y (G.live F M)) univ

variable {G} {F H M : Finset E} {Y : V → ℝ} {x z : E} {a r B : ℝ}

lemma reply_ok (dj : Disjoint F M) (hx : x ∈ F) (sub : H ⊆ (F.erase x).erase z)
    (v : V) :
    G.danger r a B H (G.nextY F Y x) (G.live H (insert x M)) v ≤
    G.proposed r a B F Y (G.live F M) x z v := by
  by_cases live' : v ∈ G.live H (insert x M)
  · have inU := (mem_filter.mp live').2
    have old : v ∈ G.live F M := by
      refine mem_filter.mpr ⟨mem_univ _,fun y hy => ?_⟩
      rcases mem_union.mp (inU hy) with h|h
      · exact mem_union_left _ (mem_erase.mp (mem_erase.mp (sub h)).2).2
      rcases mem_insert.mp h with rfl|h
      · exact mem_union_left _ hx
      · exact mem_union_right _ h
    have same : G.left H v = G.left (F.erase x) v := by
      ext y
      rw [left,left,mem_inter,mem_inter]
      constructor
      · exact fun m => ⟨(mem_erase.mp (sub m.1)).2,m.2⟩
      intro m
      rcases mem_union.mp (inU m.2) with k|k
      · exact ⟨k,m.2⟩
      have fresh := mem_erase.mp m.1
      exact ((mem_insert.mp k).elim fresh.1 (disjoint_left.mp dj fresh.2)).elim
    have off : z ∉ G.left (F.erase x) v := by
      rw [← same]
      exact fun m => (mem_erase.mp (sub (mem_inter.mp m).1)).1 rfl
    rw [proposed,ite_eq_right off,danger,danger,ite_eq_left live',ite_eq_left old,bill,bill,same]
  · rw [danger,ite_eq_right live']
    unfold proposed danger
    split_ifs <;> first | exact le_rfl | positivity

lemma Ready.move (w : G.Ready r a F M Y) (ha : 0 < a) (hx : x ∈ F) :
    ∃ H, Respond (F.erase x) H ∧ G.Ready r a H (insert x M) (G.nextY F Y x) := by
  obtain ⟨z,_,ok⟩ := can_choose w.positive ha hx w.safe
  obtain ⟨R,resp,sub⟩ := response (F.erase x) z
  refine ⟨R,resp,?_,fun v => add_pos_of_pos_of_nonneg (w.positive v) (raise_nn w.positive),
    ?_⟩
  · refine disjoint_left.mpr fun y hy h => ?_
    obtain ⟨ne,here⟩ := mem_erase.mp (mem_erase.mp (sub hy)).2
    exact (mem_insert.mp h).elim ne (disjoint_left.mp w.apart here)
  · apply Net.lower ok _ (reply_ok w.apart hx sub)
    intro v
    unfold danger
    split <;> first | exact le_rfl | positivity
end Watch
end
end Hood

namespace Hood
open Finset Real
open Classical
noncomputable section
variable {E : Type} [DecidableEq E] {n D : ℕ} {r : ℝ} {F M X : Finset E}

namespace Watch
variable {V : Type} [DecidableEq V] [Fintype V] {G : Watch V E n} {Y : V → ℝ}

lemma Ready.finish (w : G.Ready r (seed n G.D r) F M Y)
    (hn : 0 < n) (hd : 0 < G.D) (hr : 0 < r) (big : Good n G.D r) :
    ∀ v, ¬ G.pool v ⊆ M := by
  intro v full
  have empty : G.left F v = ∅ :=
    disjoint_iff_inter_eq_empty.mp (w.apart.mono_right full)
  have mem : v ∈ G.live F M := mem_filter.mpr ⟨mem_univ _,Subset.trans full subset_union_right⟩
  have low := last_payment hn hd hr (w.positive v) big
  have test := w.safe.small (mem_univ v)
  have eq : limit n G.D (seed n G.D r) = cap n G.D r := by
    unfold limit seed cap
    field_simp
  rw [danger,ite_eq_left mem,bill,empty,card_empty,sum_empty,add_zero,
    exp_lt_one_iff,sub_neg,eq] at test
  exact (not_lt_of_ge low) test

lemma strict_play {F M : Finset E} {Y : V → ℝ}
    (w : G.Ready r (seed n G.D r) F M Y)
    (hn : 0 < n) (hd : 0 < G.D) (hr : 0 < r) (big : Good n G.D r) :
    Forces (fun M => ∀ v, ¬ G.pool v ⊆ M) F M := by
  rcases F.eq_empty_or_nonempty with rfl|ne
  · exact .done (w.finish hn hd hr big)
  apply Forces.play ne
  intro x hx
  obtain ⟨H,resp,ok⟩ := w.move (seed_pos hn hd hr) hx
  exact ⟨H,resp,strict_play ok hn hd hr big⟩
termination_by F.card
decreasing_by
  apply lt_of_le_of_lt _ (card_erase_lt_of_mem hx)
  rcases resp with ⟨_,_,rfl⟩|⟨_,rfl⟩
  · exact card_le_card (erase_subset _ _)
  · simp

lemma strict_begin (sub : ∀ v, G.pool v ⊆ X)
    (hn : 0 < n) (hd : 0 < G.D) (hr : 0 < r) (big : Good n G.D r) :
    Forces (fun M => ∀ v, ¬ G.pool v ⊆ M) X ∅ := by
  apply strict_play (Y:=fun _ => seed n G.D r) _ hn hd hr big
  refine ⟨disjoint_empty_right _,fun _ => seed_pos hn hd hr,?_⟩
  have eq : G.live X ∅ = univ := by
    ext v
    simp [live,sub v]
  rw [eq]
  exact launch hn _ (seed_pos hn hd hr) sub
end Watch

end
end Hood
