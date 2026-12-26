import PolynomialChoice

/-! Ticket averages, the distance-three graph and the response to a chosen mark.
    V indexes winning sets, E is the point type and d is the watched size. -/
namespace Hood
open Finset
noncomputable section
open Classical

variable {V J : Type} [DecidableEq V] {G : Net V} {S : Finset V}
  {U : Finset J} {A : J → Finset V} {L : ℝ}

def hits (U : Finset J) (A : J → Finset V) (v : V) :=
  (U.filter (fun j => v ∈ A j)).card


open Real

/-- C is the raw mark count. b counts chosen marks, with every positive value
    permanently switching off this coordinate. -/
def risk (T : ℕ) (L : ℝ) (C b : ℕ) : ℝ :=
  if b = 0 then exp ((C:ℝ)/T - L) else 0

lemma risk_nn (T L C b) : 0 ≤ risk T L C b := by
  unfold risk
  split <;> positivity

lemma mean (nu : U.Nonempty) (A : J → Finset V) (v : V) (C B : ℕ) (L : ℝ) :
    ∑ j ∈ U, risk U.card L (C+hits U A v) (B + if v ∈ A j then 1 else 0)
      ≤ U.card * risk U.card L C B := by
  let q := (hits U A v:ℝ)/U.card
  have pt : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr nu
  have e : ∀ j, risk U.card L (C+hits U A v) (B + if v ∈ A j then 1 else 0) =
      risk U.card L C B * exp q * (1 - if v ∈ A j then 1 else 0) := by
    intro j
    by_cases h : v ∈ A j
    · simp [risk,h]
    by_cases b : B = 0
    · simp [risk,b,h,q,add_div,← exp_add]; ring
    simp [risk,b,h]
  have cut : exp q * (U.card - (hits U A v:ℝ)) ≤ U.card := by
    rw [← le_div_iff₀' (exp_pos q),div_eq_mul_inv,← exp_neg]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-q)) pt.le
    have qT : (U.card:ℝ)*q = hits U A v := mul_div_cancel₀ _ pt.ne'
    linarith
  simp_rw [e]
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one,mul_assoc,mul_comm (U.card:ℝ)]
  exact mul_le_mul_of_nonneg_left cut (risk_nn _ _ _ _)

def Within (G : Net V) (S : Finset V) (T : ℕ) (L : ℝ) (C B : V → ℕ) :=
  G.Safe (fun v => risk T L (C v) (B v)) S

def nextCredit (U : Finset J) (A : J → Finset V) (C : V → ℕ) (v : V) := C v + hits U A v
def nextCount (A : J → Finset V) (j : J) (B : V → ℕ) (v : V) := B v + if v ∈ A j then 1 else 0

def Together (G : Net V) (U : Finset J) (A : J → Finset V) :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ v ∈ A i, ∀ w ∈ A j, v ∈ G.near w

lemma ticket {C B : V → ℕ} (nu : U.Nonempty)
    (safe : Within G S U.card L C B) (cl : Together G U A) :
    ∃ j ∈ U, Within G S U.card L (nextCredit U A C) (nextCount A j B) := by
  let y := fun j v => risk U.card L (nextCredit U A C v) (nextCount A j B v)
  have loc : ∀ i ∈ U, ∀ v, risk U.card L (C v) (B v) ≠ y i v → ∃ t ∈ U, v ∈ A t := by
    intro i hi v diff
    by_contra! absent
    have eq : U.filter (fun j => v ∈ A j) = ∅ := filter_eq_empty_iff.mpr absent
    apply diff
    simp [y,nextCredit,nextCount,hits,eq,absent i hi]
  refine Net.choose safe nu y (fun _ _ _ => risk_nn _ _ _ _) ?_
    (fun v => mean nu A v _ _ _)
  intro i hi j hj v w hv hw
  obtain ⟨r,hr,hv⟩ := loc i hi v hv
  obtain ⟨t,ht,hw⟩ := loc j hj w hw
  exact cl _ hr _ ht _ hv _ hw

end
end Hood



/-! Each vertex watches d edges. Every edge can have up to r watchers. -/
namespace Hood
open Finset
noncomputable section
open Classical

structure Watch (V E : Type) (d : ℕ) where
  r : ℕ
  see : E → Finset V
  pool : V → Finset E
  agrees : ∀ v e, v ∈ see e ↔ e ∈ pool v
  size : ∀ v, (pool v).card = d
  rank : ∀ e, (see e).card ≤ r

variable {V E : Type} [DecidableEq V] [DecidableEq E] {d : ℕ}

omit [DecidableEq V] in
lemma cover_size {s : Finset V} {f : V → Finset E} {r n : ℕ}
    (h : s.card ≤ n) (hi : ∀ v, (f v).card ≤ r) : (s.biUnion f).card ≤ n*r :=
  card_biUnion_le.trans ((sum_le_sum (fun v _ => hi v)).trans
    ((sum_const_nat (fun _ _ => rfl : ∀ _ ∈ s, r = r)).le.trans (Nat.mul_le_mul_right _ h)))

namespace Watch
variable (G : Watch V E d) {x y z : V} {e : E}

def nb (x : V) : Finset V := insert x ((G.pool x).biUnion G.see)
def ball (x : V) := (G.nb x).biUnion (fun y => (G.nb y).biUnion G.nb)

omit [DecidableEq E] in
lemma diagonal (x : V) : x ∈ G.nb x := mem_insert_self _ _

omit [DecidableEq E] in
lemma share (hx : x ∈ G.see e) (hy : y ∈ G.see e) : y ∈ G.nb x :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨e,(G.agrees x e).mp hx,hy⟩)

omit [DecidableEq E] in
lemma rev (h : x ∈ G.nb y) : y ∈ G.nb x := by
  rcases mem_insert.mp h with rfl|h
  · exact G.diagonal _
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
  exact G.share hx ((G.agrees y e).mpr he)

omit [DecidableEq E] in
lemma route {w : V} (hu : x ∈ G.nb y) (hv : y ∈ G.nb z) (hw : z ∈ G.nb w) :
    x ∈ G.ball w := mem_biUnion.mpr ⟨z,hw,mem_biUnion.mpr ⟨y,hv,hu⟩⟩

def net : Net V where
  near := G.ball
  self := fun v => G.route (G.diagonal v) (G.diagonal v) (G.diagonal v)
  symm := by
    intro x y h
    obtain ⟨z,yz,h⟩ := mem_biUnion.mp h
    obtain ⟨w,zw,wx⟩ := mem_biUnion.mp h
    exact G.route (G.rev yz) (G.rev zw) (G.rev wx)

omit [DecidableEq E] in
lemma width (x : V) : (G.nb x).card ≤ G.r*d+1 := by
  apply (card_insert_le _ _).trans
  rw [Nat.mul_comm G.r]
  exact Nat.add_le_add_right (cover_size (G.size x).le G.rank) _

omit [DecidableEq E] in
lemma volume (x : V) : (G.net.near x).card ≤ (G.r*d+1)^3 := by
  rw [pow_succ,pow_two]
  exact le_trans (cover_size (G.width x) (fun y => cover_size (G.width y) G.width))
    (by rw [Nat.mul_assoc])

def taken (A : Finset V) (m : V → ℕ) (v : V) := m v + if v ∈ A then 1 else 0

end Watch
end
end Hood

namespace Hood.Watch
open Finset
open Classical
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] {d : ℕ}
    (G : Watch V E d) {m w : V → ℕ} {e : E}

abbrev Ticket (V E : Type) := V × ℕ × E

def batch (w : V → ℕ) (u : V) : Finset (Ticket V E) :=
  {u} ×ˢ (range (w u) ×ˢ G.pool u)

def book (e : E) (w : V → ℕ) := (G.see e).biUnion (G.batch w)

def marked (F : Finset E) (j : Ticket V E) :=
  if j.2.2 ∈ F then G.see j.2.2 else {j.1}

omit [DecidableEq V] [DecidableEq E] in
lemma lot {t : Ticket V E} {u : V} :
    t ∈ G.batch w u ↔ t.1 = u ∧ t.2.1 < w u ∧ t.2.2 ∈ G.pool u := by
  simp only [batch,mem_product,mem_singleton,mem_range]

omit [DecidableEq V] [DecidableEq E] in
lemma lots_disjoint (e : E) (w : V → ℕ) : (G.see e : Set V).PairwiseDisjoint (G.batch w) :=
  fun _ _ _ _ ne => disjoint_left.mpr (fun _ a b => ne ((G.lot.mp a).1.symm.trans (G.lot.mp b).1))

omit [DecidableEq V] [DecidableEq E] in
lemma batch_size (w : V → ℕ) (u : V) : (G.batch w u).card = w u*d := by
  simp [batch,card_product,G.size]

variable {j : Ticket V E}

lemma reaches (F : Finset E) (hj : j ∈ G.batch w u) :
    u ∈ G.marked F j ∧ ∀ v ∈ G.marked F j, v ∈ G.nb u := by
  obtain ⟨eq,_,h⟩ := G.lot.mp hj
  unfold marked
  split
  · have hu := (G.agrees u _).mpr h
    exact ⟨hu,fun _ hv => G.share hu hv⟩
  · rw [eq]
    exact ⟨mem_singleton_self _,fun _ hv => (mem_singleton.mp hv).symm ▸ G.diagonal _⟩

lemma together (F : Finset E) (e : E) (w : V → ℕ) :
    Together G.net (G.book e w) (G.marked F) := by
  intro i hi j hj x hx y hy
  obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
  obtain ⟨v,hv,hj⟩ := mem_biUnion.mp hj
  exact G.route ((G.reaches F hi).2 _ hx) (G.share hv hu) (G.rev ((G.reaches F hj).2 _ hy))

end
end Hood.Watch

namespace Hood
open Finset
open Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [DecidableEq E] {d : ℕ}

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

lemma Respond.sub {F H : Finset E} (h : Respond F H) : H ⊆ F := by
  rcases h with ⟨_,_,rfl⟩|⟨_,rfl⟩
  · exact erase_subset _ _
  · exact empty_subset _

namespace Watch
variable (G : Watch V E d) {F H : Finset E} {e : E} {w : V → ℕ} {j : Ticket V E}

def count (F : Finset E) (v : V) := (F ∩ G.pool v).card

def Room (m b : V → ℕ) (F : Finset E) :=
  ∀ v, m v + b v + G.count F v ≤ d + if G.count F v = 0 then 1 else 0

def Pays (F H : Finset E) (A : Finset V) :=
  ∀ v ∈ A, 0 < G.count F v → G.count H v < G.count F v

omit [DecidableEq V] in
lemma count_mono (v : V) (sub : H ⊆ F) :
    G.count H v ≤ G.count F v := card_le_card (inter_subset_inter sub Subset.rfl)

omit [DecidableEq V] in
lemma count_less (h : e ∈ F) (v : V) (hv : v ∈ G.see e) :
    G.count (F.erase e) v < G.count F v := by
  apply card_lt_card
  refine ⟨inter_subset_inter (erase_subset _ _) Subset.rfl,fun sub => ?_⟩
  exact notMem_erase _ _ (mem_inter.mp (sub (mem_inter.mpr ⟨h,(G.agrees v _).mp hv⟩))).1

omit [DecidableEq V] in
lemma count_pos (h : e ∈ F) {v : V} (hv : v ∈ G.see e) : 0 < G.count F v :=
  card_pos.mpr ⟨e,mem_inter.mpr ⟨h,(G.agrees v _).mp hv⟩⟩

omit [DecidableEq V] in
lemma pay_one (F : Finset E) (u : V) :
    ∃ H, Respond F H ∧ G.Pays F H {u} := by
  by_cases pos : 0 < G.count F u
  · obtain ⟨f,hf⟩ := card_pos.mp pos
    obtain ⟨hf,hu⟩ := mem_inter.mp hf
    refine ⟨_,.inl ⟨_,hf,rfl⟩,?_⟩
    intro v hv _
    rw [mem_singleton.mp hv]
    exact G.count_less hf _ ((G.agrees _ _).mpr hu)
  obtain ⟨H,h⟩ := some_reply F
  refine ⟨H,h,?_⟩
  intro v hv h
  exact (pos ((mem_singleton.mp hv) ▸ h)).elim

omit [DecidableEq V] in
lemma realize (F : Finset E) (j : Ticket V E) :
    ∃ H, Respond F H ∧ G.Pays F H (G.marked F j) := by
  unfold marked
  split
  · next h => exact ⟨_,.inl ⟨_,h,rfl⟩,fun _ hv _ => G.count_less h _ hv⟩
  · exact G.pay_one F _

lemma spent (he : e ∈ F) (hj : j ∈ G.book e w) :
    ∀ v ∈ G.marked (F.erase e) j, 0 < G.count F v := by
  intro v hv
  unfold marked at hv
  split at hv
  · next h => exact G.count_pos (mem_erase.mp h).2 hv
  obtain ⟨u,hu,hj⟩ := mem_biUnion.mp hj
  rw [mem_singleton.mp hv,(G.lot.mp hj).1]
  exact G.count_pos he hu

lemma count_erase (he : e ∈ F) (v : V) :
    G.count (F.erase e) v + (if v ∈ G.see e then 1 else 0) = G.count F v := by
  have eq : F.erase e ∩ G.pool v = (F ∩ G.pool v).erase e := by ext; simp
  unfold count
  simp only [eq,G.agrees]
  by_cases h : e ∈ G.pool v
  · simpa [h] using card_erase_add_one (mem_inter.mpr ⟨he,h⟩)
  · rw [erase_eq_of_notMem (fun k => h (mem_inter.mp k).2)]
    simp [h]

lemma count_insert (hm : e ∉ F) :
    G.count (insert e F) = taken (G.see e) (G.count F) := by
  funext v
  simpa [taken,hm] using (G.count_erase (mem_insert_self e F) v).symm

variable {G}
lemma Room.step {A : Finset V} {m b : V → ℕ}
    (room : G.Room m b F) (he : e ∈ F) (rep : Respond (F.erase e) H)
    (pay : G.Pays (F.erase e) H A) (active : ∀ v ∈ A, 0 < G.count F v) :
    G.Room (taken (G.see e) m) (taken A b) H := by
  intro v
  have sub : H ⊆ F.erase e := by
    rcases rep with ⟨_,_,rfl⟩|⟨_,rfl⟩
    · exact erase_subset _ _
    · exact empty_subset _
  have hv := room v
  have dec := G.count_erase he v
  have le := G.count_mono v sub
  unfold taken
  by_cases ha : v ∈ A
  · have := active v ha
    have := pay v ha
    simp only [ha,ite_true]
    split_ifs at * <;> omega
  · simp only [ha,ite_false]
    split_ifs at * <;> omega
end Watch
end
end Hood
