import Strategy
import Mathlib.Data.Fintype.Card

namespace Hood
open Finset
open Classical
noncomputable section
variable {P I : Type}

/-- Points still free when Maker owns M and Breaker owns B on the board X. -/
def free (X M B : Finset P) : Finset P := X \ (M ∪ B)

/-- A Breaker strategy: from Maker's latest move and earlier moves (latest first) to a point. -/
abbrev Strategy (P : Type) := P → List P → P

/-- Positions with Maker to move that arise when Breaker follows σ and Maker plays anything.
    `last` : Maker took the last point, Breaker has no reply. -/
inductive Reach (X : Finset P) (σ : Strategy P) : List P → Finset P → Finset P → Prop
  | start : Reach X σ [] ∅ ∅
  | round {h M B x} : Reach X σ h M B → x ∈ free X M B →
      (free X (insert x M) B).Nonempty →
      Reach X σ (x::h) (insert x M) (insert (σ x h) B)
  | last {h M B x} : Reach X σ h M B → x ∈ free X M B →
      free X (insert x M) B = ∅ → Reach X σ (x::h) (insert x M) B

/-- Maker moves first. σ is always legal, and Maker never owns a whole winning set,
    neither directly after her own move nor after Breaker's reply. -/
def BreakerWins (X : Finset P) (A : I → Finset P) : Prop :=
  ∃ σ : Strategy P, ∀ h M B, Reach X σ h M B →
    (∀ i, ¬ A i ⊆ M) ∧
    ∀ x ∈ free X M B, (∀ i, ¬ A i ⊆ insert x M) ∧
      ((free X (insert x M) B).Nonempty → σ x h ∈ free X (insert x M) B)

/-! bridge -/
lemma grows {goal : Finset P → Prop} {F M} (w : Forces goal F M) : ∃ N, M ⊆ N ∧ goal N := by
  induction w with
  | done g => exact ⟨_,Subset.rfl,g⟩
  | step ne f legal all ih =>
    obtain ⟨e,he⟩ := ne
    obtain ⟨N,h,g⟩ := ih e he
    exact ⟨N,(subset_insert _ _).trans h,g⟩

lemma next {goal : Finset P → Prop} {F M} (w : Forces goal F M) {x} (hx : x ∈ F) :
    ∃ H, Respond (F.erase x) H ∧ Forces goal H (insert x M) := by
  cases w with
  | done => simp at hx
  | step ne f legal all => exact ⟨f x,legal x hx,all x hx⟩

def pos (goal : Finset P → Prop) (X : Finset P) : List P → Finset P × Finset P
  | [] => (X,∅)
  | x::h => let q := pos goal X h
    if c : ∃ H, Respond (q.1.erase x) H ∧ Forces goal H (insert x q.2) then (c.choose,insert x q.2)
    else (∅,∅)

def reply (goal : Finset P → Prop) (X : Finset P) : Strategy P
  | x, h => if c : ∃ y ∈ (pos goal X h).1.erase x, (pos goal X (x::h)).1 = ((pos goal X h).1.erase x).erase y
      then c.choose else x

lemma free_insert (X M B : Finset P) (x : P) : free X (insert x M) B = (free X M B).erase x := by
  ext z; simp [free]; tauto
lemma free_insert' (X M B : Finset P) (y : P) : free X M (insert y B) = (free X M B).erase y := by
  ext z; simp [free]; tauto

lemma follow {goal : Finset P → Prop} {X : Finset P} (w : Forces goal X ∅) {h M B}
    (r : Reach X (reply goal X) h M B) :
    pos goal X h = (free X M B, M) ∧ Forces goal (free X M B) M := by
  induction r with
  | start => simpa [pos,free] using w
  | @round h M B x _ hx ne ih =>
    obtain ⟨e,f⟩ := ih
    have c := next f hx
    have c' : ∃ H, Respond ((pos goal X h).1.erase x) H ∧ Forces goal H (insert x (pos goal X h).2) := by
      rw [e]; exact c
    have sp := c'.choose_spec
    have pe : pos goal X (x::h) = (c'.choose, insert x M) := by
      conv_lhs => rw [pos]
      simp only [dite_eq_left c']
      exact congrArg (fun z => (c'.choose, insert x z)) (congrArg Prod.snd e)
    have ex : ∃ y ∈ (pos goal X h).1.erase x,
        (pos goal X (x::h)).1 = ((pos goal X h).1.erase x).erase y := by
      rcases sp.1 with ⟨y,hy,eq⟩|⟨em,_⟩
      · exact ⟨y,hy,by rw [pe]; exact eq⟩
      · rw [e] at em; rw [free_insert] at ne; exact absurd em ne.ne_empty
    have re : reply goal X x h = ex.choose := by rw [reply]; exact dite_eq_left ex
    have rs := ex.choose_spec
    have key : c'.choose = free X (insert x M) (insert (reply goal X x h) B) := by
      rw [free_insert',free_insert,re]
      have t : c'.choose = ((pos goal X h).1.erase x).erase ex.choose :=
        (congrArg Prod.fst pe).symm.trans rs.2
      exact t.trans (congrArg (fun z => (z.erase x).erase ex.choose) (congrArg Prod.fst e))
    have t2 := (congrArg (fun z => Forces goal c'.choose (insert x z)) (congrArg Prod.snd e)).mp sp.2
    exact ⟨pe.trans (congrArg (fun z => (z,insert x M)) key),
      (congrArg (fun z => Forces goal z (insert x M)) key).mp t2⟩
  | @last h M B x _ hx em ih =>
    obtain ⟨e,f⟩ := ih
    have c' : ∃ H, Respond ((pos goal X h).1.erase x) H ∧ Forces goal H (insert x (pos goal X h).2) := by
      rw [e]; exact next f hx
    have sp := c'.choose_spec
    have pe : pos goal X (x::h) = (c'.choose, insert x M) := by
      conv_lhs => rw [pos]
      simp only [dite_eq_left c']
      exact congrArg (fun z => (c'.choose, insert x z)) (congrArg Prod.snd e)
    have key : c'.choose = free X (insert x M) B := by
      rcases sp.1 with ⟨y,hy,_⟩|⟨_,eq⟩
      · rw [e] at hy; change y ∈ (free X M B).erase x at hy
        rw [← free_insert,em] at hy; simp at hy
      · rw [em]; exact eq
    have t2 := (congrArg (fun z => Forces goal c'.choose (insert x z)) (congrArg Prod.snd e)).mp sp.2
    exact ⟨pe.trans (congrArg (fun z => (z,insert x M)) key),
      (congrArg (fun z => Forces goal z (insert x M)) key).mp t2⟩

theorem of_forces {goal : Finset P → Prop} {X : Finset P} {A : I → Finset P}
    (w : Forces goal X ∅) (g : ∀ N, goal N → ∀ i, ¬ A i ⊆ N) : BreakerWins X A := by
  refine ⟨reply goal X,fun h M B r => ?_⟩
  obtain ⟨e,f⟩ := follow w r
  refine ⟨fun i s => ?_,fun x hx => ⟨fun i s => ?_,fun ne => ?_⟩⟩
  · obtain ⟨N,mn,gn⟩ := grows f
    exact g N gn i (s.trans mn)
  · obtain ⟨H,_,fh⟩ := next f hx
    obtain ⟨N,mn,gn⟩ := grows fh
    exact g N gn i (s.trans mn)
  · have r' := Reach.round r hx ne
    obtain ⟨H,rep,_⟩ := next f hx
    have c' : ∃ H, Respond ((pos goal X h).1.erase x) H ∧ Forces goal H (insert x (pos goal X h).2) := by
      rw [e]; exact next f hx
    have pe : (pos goal X (x::h)).1 = c'.choose := by
      conv_lhs => rw [pos]
      simp only [dite_eq_left c']
    have ex : ∃ y ∈ (pos goal X h).1.erase x,
        (pos goal X (x::h)).1 = ((pos goal X h).1.erase x).erase y := by
      rcases c'.choose_spec.1 with ⟨y,hy,eq⟩|⟨em,_⟩
      · exact ⟨y,hy,by rw [pe]; exact eq⟩
      · rw [e] at em; rw [free_insert] at ne; exact absurd em ne.ne_empty
    have re : reply goal X x h = ex.choose := by rw [reply]; exact dite_eq_left ex
    have t := ex.choose_spec.1
    rw [re,free_insert]
    exact (congrArg (fun z => ex.choose ∈ z.erase x) (congrArg Prod.fst e)).mp t


/-- Any opening point for Breaker leaves the Maker-first game on the surviving sets. -/
def EitherStart (X : Finset P) (A : I → Finset P) : Prop :=
  BreakerWins X A ∧ ∀ y ∈ X, BreakerWins (X.erase y) (fun i : {i // y ∉ A i} => A i.1)

variable [Fintype I] {n D : ℕ} {r : ℝ}

/-- Good n D r is
    log (4*(D*n+1)^3) + h(n-1)/2 + r^2*log(D*n) ≤ 2*r*T(n-1)
    with h(k) = 1+1/2+...+1/k and T(k) = 1+1/√2+...+1/√k. -/
theorem maker_first (hn : 0 < n) (hd : 0 < D) (hr : 0 < r) (good : Good n D r)
    (X : Finset P) (A : I → Finset P) (sub : ∀ i, A i ⊆ X) (size : ∀ i, n ≤ (A i).card)
    (deg : ∀ x ∈ X, (univ.filter fun i => x ∈ A i).card ≤ D) : BreakerWins X A := by
  choose pool inside card using (fun i => exists_subset_card_eq (size i))
  let G : Watch I P n := {
    D := D
    see := fun x => univ.filter (fun i => x ∈ pool i)
    pool := pool
    agrees := by simp
    size := card
    rank := by
      intro x
      by_cases h : x ∈ X
      · refine le_trans (card_le_card ?_) (deg x h)
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,inside i (mem_filter.mp hi).2⟩
      · rw [filter_eq_empty_iff.mpr (fun i _ hx => h (sub i (inside i hx)))]
        simp
  }
  exact of_forces (Watch.strict_begin (G:=G) (fun i => (inside i).trans (sub i)) hn hd hr good)
    (fun N ok i win => ok i ((inside i).trans win))

/-- The finite test for one value of r. Indexed sets may repeat, either player may start. -/
theorem wins_at (hn : 0 < n) (hd : 0 < D) (hr : 0 < r) (good : Good n D r)
    (X : Finset P) (A : I → Finset P) (sub : ∀ i, A i ⊆ X) (size : ∀ i, n ≤ (A i).card)
    (deg : ∀ x ∈ X, (univ.filter fun i => x ∈ A i).card ≤ D) : EitherStart X A := by
  refine ⟨maker_first hn hd hr good X A sub size deg, fun y _ => ?_⟩
  refine maker_first hn hd hr good _ _
    (fun i x hx => mem_erase.mpr ⟨fun e => i.2 (e ▸ hx),sub _ hx⟩)
    (fun i => size _) (fun x hx => le_trans ?_ (deg x (mem_erase.mp hx).2))
  refine card_le_card_of_injOn Subtype.val (fun i hi => ?_) Subtype.val_injective.injOn
  simpa using hi

open Real

/-- Test (A) of the paper. -/
def Test (n D : ℕ) := log ((D:ℝ)*n) * (log (4*((D:ℝ)*n+1)^3) + harm (n-1)/2) ≤ rootSum (n-1)^2

lemma rootSum_nn (k : ℕ) : 0 ≤ rootSum k := by
  induction k with
  | zero => simp [rootSum]
  | succ k ih => rw [rootSum]; positivity

lemma rootSum_pos {k : ℕ} (hk : 0 < k) : 0 < rootSum k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one,rootSum]
  have := rootSum_nn k
  positivity

lemma log_size_pos (hn : 2 ≤ n) (hd : 0 < D) : 0 < log ((D:ℝ)*n) := by
  apply log_pos
  exact_mod_cast show 1 < D*n by nlinarith

/-- The best r is T(n-1)/log(D*n). -/
lemma Test.good (hn : 2 ≤ n) (hd : 0 < D) (test : Test n D) :
    Good n D (rootSum (n-1) / log ((D:ℝ)*n)) := by
  have lp := log_size_pos hn hd
  unfold Good base
  have e : 2*(rootSum (n-1)/log ((D:ℝ)*n))*rootSum (n-1) -
      (rootSum (n-1)/log ((D:ℝ)*n))^2*log ((D:ℝ)*n) = rootSum (n-1)^2/log ((D:ℝ)*n) := by
    field_simp; ring
  have t := (le_div_iff₀' lp).mpr test
  linarith

/-- No other r does better. -/
lemma Good.test (hn : 2 ≤ n) (hd : 0 < D) (good : Good n D r) : Test n D := by
  have lp := log_size_pos hn hd
  unfold Good base at good
  unfold Test
  nlinarith [sq_nonneg (rootSum (n-1) - r*log ((D:ℝ)*n)), mul_le_mul_of_nonneg_left good lp.le]

/-- Theorem 2. Either player may start and indexed sets may repeat. -/
theorem wins (hn : 2 ≤ n) (hd : 0 < D) (test : Test n D)
    (X : Finset P) (A : I → Finset P) (sub : ∀ i, A i ⊆ X) (size : ∀ i, n ≤ (A i).card)
    (deg : ∀ x ∈ X, (univ.filter fun i => x ∈ A i).card ≤ D) : EitherStart X A :=
  wins_at (by omega) hd (div_pos (rootSum_pos (by omega)) (log_size_pos hn hd))
    (test.good hn hd) X A sub size deg

section Guards
/-- Guard: the definition is not vacuous. One winning set {p} is lost for Breaker. -/
theorem not_wins_point (p : P) : ¬ BreakerWins {p} (fun _ : Unit => {p}) := by
  rintro ⟨σ,h⟩
  exact ((h _ _ _ .start).2 p (by simp [free])).1 () (by simp)

/-- Guard: two sets {p,a}, {p,b} (n = 2, D = 2): Maker wins. -/
theorem not_wins_cherry : ¬ BreakerWins (univ : Finset (Fin 3))
    (fun i : Bool => if i then ({0,1} : Finset (Fin 3)) else {0,2}) := by
  rintro ⟨σ,h⟩
  have s := h _ _ _ (.start (X:=univ) (σ:=σ))
  have f0 : (0:Fin 3) ∈ free univ ∅ ∅ := by simp [free]
  have ne : (free (univ : Finset (Fin 3)) (insert (0:Fin 3) ∅) ∅).Nonempty := ⟨1,by simp [free]⟩
  have r := Reach.round (.start (X:=univ) (σ:=σ)) f0 ne
  have l := (s.2 0 f0).2 ne
  have t := (h _ _ _ r).2
  generalize σ 0 [] = y at *
  have : y = 1 ∨ y = 2 := by
    simp [free] at l; omega
  rcases this with rfl|rfl
  · exact (t 2 (by simp [free])).1 false (by intro z; simp; tauto)
  · exact (t 1 (by simp [free])).1 true (by intro z; simp; tauto)
end Guards
end
end Hood

#print axioms Hood.wins_at
#print axioms Hood.wins
#print axioms Hood.not_wins_point
#print axioms Hood.not_wins_cherry
