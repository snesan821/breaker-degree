import Tickets

/-! The sum over free watched points records tickets still available to pay for later attacks. -/

namespace Hood.Watch
open Finset
open Classical
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] {d K s : ℕ}
    {G : Watch V E d} {e : E} {w P : V → ℕ}

def inc (A : Finset V) (P w : V → ℕ) (v : V) := P v + if v ∈ A then w v else 0
def amount (A : Finset V) (P : V → ℕ) := ∑ v ∈ A, P v
def weight (s : ℕ) (A : Finset V) (P : V → ℕ) := ∑ v ∈ A, (s+P v)
structure Plan (G : Watch V E d) (s K : ℕ) (P : V → ℕ) (e : E) (w : V → ℕ) : Prop where
  pos : 0 < weight s (G.see e) P
  sum : ∑ v ∈ G.see e, w v = K+G.r
  pay : ∀ v ∈ G.see e, K*(s+P v) ≤ w v * weight s (G.see e) P

omit [DecidableEq E] in
lemma plan (hs : 0 < s) (ne : (G.see e).Nonempty) (K : ℕ) (P : V → ℕ) :
    ∃ w, Plan G s K P e w := by
  let A := G.see e
  let H := weight s A P
  let q := fun v => K*(s+P v)/H
  have pos : 0 < H := by
    obtain ⟨v,hv⟩ := ne
    exact lt_of_lt_of_le (Nat.add_pos_left hs (P v)) (single_le_sum (f:=fun u => s+P u)
      (fun _ _ => Nat.zero_le _) hv)
  have budget : ∑ v ∈ A, q v ≤ K := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [sum_mul]
    have le := sum_le_sum (s:=A) (fun v _ => Nat.div_mul_le_self (K*(s+P v)) H)
    rw [← mul_sum] at le
    exact le
  let g := fun v => q v + 1
  have le : ∑ v ∈ A, g v ≤ K + G.r := by
    unfold g
    rw [sum_add_distrib,sum_const_nat (m:=1) (fun _ _ => rfl),Nat.mul_one]
    exact Nat.add_le_add budget (G.rank e)
  obtain ⟨v,hv⟩ := ne
  let w := fun u => g u + if u=v then K + G.r - ∑ x ∈ A, g x else 0
  refine ⟨w,pos,?_,?_⟩
  · unfold w
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left hv]
    exact Nat.add_sub_of_le le
  intro u _
  have a : K*(s+P u) < H * (q u + 1) := Nat.lt_mul_div_succ _ pos
  rw [Nat.mul_comm H] at a
  exact a.le.trans (Nat.mul_le_mul_right H (show g u ≤ w u from Nat.le_add_right _ _))

lemma Plan.length (hp : Plan G s K P e w) : (G.book e w).card = (K+G.r)*d := by
  rw [book,card_biUnion (G.lots_disjoint e w)]
  simp_rw [G.batch_size]
  rw [← sum_mul,hp.sum]

variable (G : Watch V E d) {F H : Finset E}

def bank (P : V → ℕ) (F : Finset E) (v : V) :=
  ∑ e ∈ F ∩ G.pool v, amount (G.see e) P

lemma new_labels (A : Finset V) (e : E) (P w : V → ℕ) :
    amount (G.see e) (inc A P w) = amount (G.see e) P +
        ∑ u ∈ A, if e ∈ G.pool u then w u else 0 := by
  have eq : (G.see e).filter (fun u => u ∈ A) = A.filter (fun u => e ∈ G.pool u) := by
    ext; simp [G.agrees,and_comm]
  unfold amount inc
  rw [sum_add_distrib,← sum_filter,← sum_filter,eq]

lemma paid_by (F : Finset E) (v u : V) (w : V → ℕ) :
    (∑ f ∈ F ∩ G.pool v, if f ∈ G.pool u then w u else 0)
      ≤ hits (G.batch w u) (G.marked F) v := by
  let J := (F ∩ G.pool v) ∩ G.pool u
  have sub : ({u} ×ˢ (range (w u) ×ˢ J)) ⊆ (G.batch w u).filter (fun j => v ∈ G.marked F j) := by
    intro t ht
    simp only [mem_product,mem_singleton,mem_range,J,mem_inter] at ht
    obtain ⟨eq,hw,⟨hf,hv⟩,hu⟩ := ht
    refine mem_filter.mpr ⟨G.lot.mpr ⟨eq,hw,hu⟩,?_⟩
    simpa [marked,hf] using (G.agrees v _).mpr hv
  have le := card_le_card sub
  rw [card_product,card_singleton,one_mul,card_product,card_range] at le
  have eq : (F ∩ G.pool v).filter (fun f => f ∈ G.pool u) = J := by ext; simp [J,and_assoc]
  rw [← sum_filter,eq,sum_const_nat (m:=w u) (fun _ _ => rfl),Nat.mul_comm]
  exact le

lemma increase (P w : V → ℕ) (e : E) (F : Finset E) (v : V) :
    bank G (inc (G.see e) P w) F v ≤ bank G P F v + hits (G.book e w) (G.marked F) v := by
  unfold bank
  simp_rw [new_labels]
  rw [sum_add_distrib,sum_comm (s:=F ∩ G.pool v) (t:=G.see e)]
  apply Nat.add_le_add_left
  have ds : (G.see e : Set V).PairwiseDisjoint
      (fun u => (G.batch w u).filter (fun j => v ∈ G.marked F j)) :=
    fun _ a _ b h => Disjoint.mono (filter_subset _ _) (filter_subset _ _) (G.lots_disjoint e w a b h)
  rw [hits,book,filter_biUnion,card_biUnion ds]
  exact sum_le_sum fun u _ => paid_by G F v u w

lemma withdraw (he : e ∈ F) (P : V → ℕ) (v : V) :
    bank G P (F.erase e) v + (if v ∈ G.see e then amount (G.see e) P else 0) = bank G P F v := by
  have eq : F.erase e ∩ G.pool v = (F ∩ G.pool v).erase e := by
    ext t
    simp
  unfold bank
  simp only [eq,G.agrees]
  by_cases a : e ∈ G.pool v
  · simp only [a,ite_true]
    exact sum_erase_add _ _ (mem_inter.mpr ⟨he,a⟩)
  · rw [erase_eq_of_notMem (fun k => a (mem_inter.mp k).2)]
    simp [a]

/-- Every ticket marks its owner, even when the named point is taken. -/
lemma owner (hv : v ∈ G.see e) (F : Finset E) :
    w v * d ≤ hits (G.book e w) (G.marked F) v := by
  rw [← G.batch_size]
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,hv,hj⟩,(G.reaches F hj).1⟩

/-- R counts withdrawals. On the last attack we use the *old* credit. -/
def Funded (P R C : V → ℕ) (F : Finset E) :=
  ∀ v, R v + G.bank P F v ≤ C v ∧ P v * d ≤ C v

def draw (G : Watch V E d) (P R : V → ℕ) (e : E) :=
  inc (G.see e) R (fun _ => amount (G.see e) P)

variable {G} {R C : V → ℕ}

omit [DecidableEq V] in
lemma Funded.trim (a : G.Funded P R C F) (sub : H ⊆ F) : G.Funded P R C H := by
  intro v
  have le : G.bank P H v ≤ G.bank P F v :=
    sum_le_sum_of_subset (inter_subset_inter sub Subset.rfl)
  exact ⟨(Nat.add_le_add_left le _).trans (a v).1,(a v).2⟩

lemma Funded.withdraw (a : G.Funded P R C F) (he : e ∈ F) (v : V) :
    G.draw P R e v + G.bank P (F.erase e) v ≤ C v := by
  rw [draw,inc,add_assoc,add_comm _ (G.bank P (F.erase e) v),G.withdraw he]
  exact (a v).1

lemma Funded.step (a : G.Funded P R C F) (he : e ∈ F) (w : V → ℕ) :
    G.Funded (inc (G.see e) P w) (G.draw P R e)
      (nextCredit (G.book e w) (G.marked (F.erase e)) C) (F.erase e) := by
  intro v
  unfold nextCredit
  constructor
  · have pay := a.withdraw he v
    have extra := G.increase P w e (F.erase e) v
    omega
  · unfold inc
    rw [Nat.add_mul]
    apply Nat.add_le_add (a v).2
    split
    · next h => exact G.owner h _
    · simp

open Real

/-- Supporting line to log (1 + K/H) at the allowed average H = Z. -/
def slope (K Z : ℝ) := K / (Z * (Z+K))

lemma tangent {k z x : ℝ} (hk : 0 < k) (hz : 0 < z) (hx : 0 < x) :
    log (1+k/z) + slope k z * (z-x) ≤ log (1+k/x) := by
  have h := one_sub_inv_le_log_of_pos (show 0 < (1+k/x)/(1+k/z) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  have correction : slope k z * (z-x) ≤ 1 - ((1+k/x)/(1+k/z))⁻¹ := by
    unfold slope
    field_simp
    nlinarith only [mul_nonneg hk.le (sq_nonneg (z-x)),sq_nonneg (z-x)]
  linarith

/-- The running supporting-line inequality stores the convexity argument in
    two counters. P counts labels, R sums the past balances withdrawn. -/
def Growth (s K D : ℕ) (Z : ℝ) (m P R : V → ℕ) :=
  ∀ v, P v ≤ (K+D)*m v ∧
    (m v:ℝ) * (log (1+K/Z) + slope K Z * (Z-D*(s:ℝ))) ≤
      log (1+(P v:ℝ)/s) + slope K Z * R v

lemma gain {p w k s x : ℝ} (hp : 0 ≤ p) (hk : 0 < k)
    (hs : 0 < s) (hx : 0 < x) (pay : k*(s+p) ≤ w*x) :
    log (1+p/s) + log (1+k/x) ≤ log (1+(p+w)/s) := by
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  field_simp
  linarith

omit [DecidableEq E] in
lemma Growth.step {m : V → ℕ} {Z : ℝ} (hs : 0 < s) (hk : 0 < K) (hz : 0 < Z)
    (a : Growth s K G.r Z m P R) (p : Plan G s K P e w) :
    Growth s K G.r Z (taken (G.see e) m) (inc (G.see e) P w) (G.draw P R e) := by
  intro v
  by_cases hv : v ∈ G.see e
  · simp only [taken,inc,draw,hv,ite_true,Nat.mul_add,Nat.mul_one,Nat.cast_add,Nat.cast_one]
    have le : w v ≤ K+G.r :=
      (single_le_sum (fun _ _ => Nat.zero_le _) hv).trans_eq p.sum
    refine ⟨Nat.add_le_add (a v).1 le,?_⟩
    have hx : (0:ℝ) < weight s (G.see e) P := by exact_mod_cast p.pos
    have pk : (0:ℝ) < K := by positivity
    have pay := gain (w:=w v) (Nat.cast_nonneg (α:=ℝ) (P v))
      pk (show (0:ℝ) < s by positivity) hx (by exact_mod_cast p.pay v hv)
    have seed : weight s (G.see e) P ≤ G.r*s + amount (G.see e) P := by
      unfold weight amount
      rw [sum_add_distrib,sum_const_nat (m:=s) (fun _ _ => rfl)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (G.rank e)) _
    have upper : (weight s (G.see e) P:ℝ) ≤ G.r*(s:ℝ)+amount (G.see e) P := by
      exact_mod_cast seed
    have price : 0 ≤ slope K Z := by unfold slope; positivity
    linarith only [(a v).2,pay,tangent pk hz hx,mul_le_mul_of_nonneg_left upper price]
  · simpa only [taken,draw,inc,hv,ite_false,add_zero] using a v

end
end Hood.Watch
