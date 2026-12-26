import Reserves

namespace Hood
open Finset Classical Real
noncomputable section

def initialCost (n D : ℝ) := 1 + log ((D*n+1)^3)
def budget (D K s L : ℝ) := (K+D)*L + D*s

/-- Equation (1), with real coercions outside the definition. -/
def Criterion (n D K s L : ℝ) :=
  log (1+(K+D)/s * min n (L+1)) < n * log (1+K/budget D K s L)

namespace Watch
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {n s K : ℕ} {L : ℝ} {G : Watch V E n} {S M F : Finset E} {e : E}
  {C b P R w : V → ℕ}

structure Ready (G : Watch V E n) (s K : ℕ) (L : ℝ) (F M : Finset E)
    (C b P R : V → ℕ) : Prop where
  disj : Disjoint F M
  safe : Within G.net univ ((K+G.r)*n) L C b
  room : G.Room (G.count M) b F
  paid : G.Funded P R C F
  growth : Growth s K G.r (budget G.r K s L) (G.count M) P R
  short : ∀ v, G.count M v < n

/-- Contradiction on a hypothetical final attack. The prior credit c bounds
    both the total withdrawals r and the prior labels p₀, separately. -/
lemma final_attack {n D K s L c p₀ p r : ℝ}
    (hn : 0 < n) (hk : 0 < K) (hs : 0 < s) (hd : 0 ≤ D) (hl : 0 < L)
    (hp : 0 ≤ p) (crit : Criterion n D K s L)
    (credit : c < L*((K+D)*n)) (paid : r ≤ c) (own : p₀*n ≤ c)
    (last : p ≤ p₀ + (K+D)) (all : p ≤ (K+D)*n)
    (growth : n * (log (1+K/budget D K s L) +
      slope K (budget D K s L) * (budget D K s L-D*s)) ≤
      log (1+p/s) + slope K (budget D K s L) * r) : False := by
  have lim : p ≤ (K+D) * min n (L+1) := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ K+D)]
    refine le_min all ?_
    have prior : p₀ ≤ (K+D)*L := (mul_le_mul_iff_left₀ hn).mp (by linarith)
    linarith
  have upper : log (1+p/s) ≤ log (1+(K+D)/s * min n (L+1)) := by
    rw [div_mul_eq_mul_div]
    exact log_le_log (by positivity) (by gcongr)
  have price : 0 ≤ slope K (budget D K s L) := by unfold slope budget; positivity
  have draw : r ≤ n*(budget D K s L-D*s) := by unfold budget; linarith
  unfold Criterion at crit
  linarith only [growth,upper,crit,mul_le_mul_of_nonneg_left draw price]

lemma Ready.no_last (hn : 0 < n) (hs : 0 < s) (hk : 0 < K) (hl : 0 < L)
    (crit : Criterion n G.r K s L) (a : Ready G s K L F M C b P R)
    (he : e ∈ F) (plan : Plan G s K P e w) (v : V) :
    taken (G.see e) (G.count M) v < n := by
  by_cases hv : v ∈ G.see e
  · have free := G.count_pos he hv
    have room := a.room v
    rw [ite_eq_right free.ne'] at room
    have short := a.short v
    by_contra! full
    have eq : taken (G.see e) (G.count M) v = n := by
      simp only [taken,hv,ite_true] at full ⊢
      omega
    have unmarked : b v = 0 := by
      simp only [taken,hv,ite_true] at full
      omega
    have low : risk ((K+G.r)*n) L (C v) (b v) < 1 :=
      Net.Safe.small (p:=fun u => risk ((K+G.r)*n) L (C u) (b u)) a.safe (mem_univ v)
    rw [risk,ite_eq_left unmarked,exp_lt_one_iff,sub_neg] at low
    have credit := (div_lt_iff₀ (by positivity)).mp low
    push_cast at credit
    have hz : 0 < budget G.r K s L := by unfold budget; positivity
    have g := a.growth.step hs hk hz plan v
    rw [eq] at g
    have labels : inc (G.see e) P w v ≤ P v + (K+G.r) := by
      rw [inc,ite_eq_left hv]
      exact Nat.add_le_add_left ((single_le_sum (fun _ _ => Nat.zero_le _) hv).trans_eq plan.sum) _
    have wd := (Nat.le_add_right _ _).trans (a.paid.withdraw he v)
    exact final_attack (p₀:=P v) (p:=inc (G.see e) P w v) (r:=G.draw P R e v)
      (by positivity) (by positivity) (by positivity) (by positivity) hl (by positivity)
      crit credit (by exact_mod_cast wd) (by exact_mod_cast (a.paid v).2)
      (by exact_mod_cast labels) (by exact_mod_cast g.1) g.2
  · simpa [taken,hv] using a.short v

lemma Ready.reply (hn : 0 < n) (hs : 0 < s) (hk : 0 < K) (hl : 0 < L)
    (crit : Criterion n G.r K s L) (a : Ready G s K L F M C b P R) (he : e ∈ F) :
    ∃ H, Respond (F.erase e) H ∧ ∃ C' b' P' R', Ready G s K L H (insert e M) C' b' P' R' := by
  have fresh := disjoint_left.mp a.disj he
  have dj : ∀ H, Respond (F.erase e) H → Disjoint H (insert e M) := by
    intro H hr
    refine disjoint_left.mpr fun f hf h => ?_
    have f0 := mem_erase.mp (hr.sub hf)
    exact (mem_insert.mp h).elim f0.1 (disjoint_left.mp a.disj f0.2)
  rcases (G.see e).eq_empty_or_nonempty with blank|watch
  · obtain ⟨H,hr⟩ := some_reply (F.erase e)
    have same : G.count (insert e M) = G.count M := by
      rw [G.count_insert fresh,blank]
      ext; simp [taken]
    refine ⟨H,hr,C,b,P,R,dj H hr,a.safe,?_,a.paid.trim (hr.sub.trans (erase_subset _ _)),?_,?_⟩
    · rw [G.count_insert fresh]
      have blank0 : taken (∅ : Finset V) b = b := by ext; simp [taken]
      simpa only [blank0] using a.room.step (A:=∅) he hr
        (by simp [Pays]) (fun _ x => (notMem_empty _ x).elim)
    · rw [same]; exact a.growth
    · rw [same]; exact a.short
  obtain ⟨w,hp⟩ := plan (G:=G) hs watch K P
  have short := a.no_last hn hs hk hl crit he hp
  have nb : (G.book e w).Nonempty := card_pos.mp (by rw [hp.length]; positivity)
  have sa := a.safe
  rw [← hp.length] at sa
  obtain ⟨j,hj,nxt⟩ := ticket nb sa (G.together (F.erase e) e w)
  rw [hp.length] at nxt
  obtain ⟨H,hr,pay⟩ := G.realize (F.erase e) j
  refine ⟨H,hr,_,_,_,_,dj H hr,nxt,?_,(a.paid.step he w).trim hr.sub,?_,?_⟩
  · rw [G.count_insert fresh]
    exact a.room.step he hr pay (G.spent he hj)
  · rw [G.count_insert fresh]
    exact a.growth.step hs hk (by unfold budget; positivity) hp
  · rw [G.count_insert fresh]; exact short

theorem win (hn : 0 < n) (hs : 0 < s) (hk : 0 < K) (hl : 0 < L)
    (crit : Criterion n G.r K s L) {F M : Finset E} {C b P R : V → ℕ} (a : Ready G s K L F M C b P R) :
    Forces (fun N => ∀ v, G.count N v < n) F M := by
  rcases F.eq_empty_or_nonempty with emp|ne
  · subst F; exact .done a.short
  apply Forces.play ne
  intro e he
  obtain ⟨H,hr,_,_,_,_,a'⟩ := a.reply hn hs hk hl crit he
  exact ⟨H,hr,win hn hs hk hl crit a'⟩
termination_by F.card
decreasing_by exact (card_le_card hr.sub).trans_lt (card_erase_lt_of_mem he)

theorem start (hn : 0 < n) (hs : 0 < s) (hk : 0 < K) (hl : initialCost n G.r ≤ L)
    (crit : Criterion n G.r K s L) :
    Forces (fun N => ∀ v, G.count N v < n) S ∅ := by
  have vol : (1:ℝ) ≤ (G.r*(n:ℝ)+1)^3 := one_le_pow₀ (by simp; positivity)
  have l : 0 < L := by unfold initialCost at hl; linarith [log_nonneg vol]
  apply win hn hs hk l crit (C:=fun _ => 0) (b:=fun _ => 0) (P:=fun _ => 0) (R:=fun _ => 0)
  refine ⟨by simp,?_,?_,?_,?_,?_⟩
  · have width : ∀ v, ((G.net.near v).card:ℝ) ≤ (G.r*(n:ℝ)+1)^3 :=
      fun v => by exact_mod_cast G.volume v
    refine ⟨fun _ => risk_nn _ _ _ _,fun T _ => ?_⟩
    simpa [risk] using (G.net.initial_ratio (zero_lt_one.trans_le vol) width hl T).1
  · intro v
    have le : G.count S v ≤ n := (card_le_card inter_subset_right).trans (G.size v).le
    have hz : G.count ∅ v = 0 := by simp [count]
    simp only [hz,add_zero,zero_add]
    omega
  · intro v; simp [bank,amount]
  · intro v; simp [count]
  · simp [count,hn]

end Watch
end
end Hood
#print axioms Hood.Watch.start
