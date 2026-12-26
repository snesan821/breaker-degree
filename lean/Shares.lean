import Polynomial
/-! Winning sets are the elements of V and board points the elements of E. Each set v watches the d
points in pool v, and at most D sets watch any one point. -/
namespace Hood
open Finset
noncomputable section
open Classical

structure Watch (V E : Type) (d : ℕ) where
  D : ℕ
  see : E → Finset V
  pool : V → Finset E
  agrees : ∀ v e, v ∈ see e ↔ e ∈ pool v
  size : ∀ v, (pool v).card = d
  rank : ∀ e, (see e).card ≤ D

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
lemma width (x : V) : (G.nb x).card ≤ G.D*d+1 := by
  apply (card_insert_le _ _).trans
  rw [Nat.mul_comm G.D]
  exact Nat.add_le_add_right (cover_size (G.size x).le G.rank) _

omit [DecidableEq E] in
lemma volume (x : V) : (G.net.near x).card ≤ (G.D*d+1)^3 := by
  rw [pow_succ,pow_two]
  exact le_trans (cover_size (G.width x) (fun y => cover_size (G.width y) G.width))
    (by rw [Nat.mul_assoc])

end Watch
end
end Hood

namespace Hood
open Real
noncomputable section

/-- h(k) = 1 + 1/2 + ... + 1/k -/
def harm : ℕ → ℝ
  | 0 => 0
  | k+1 => harm k + 1 / ((k:ℝ)+1)

/-- T(k) = 1 + 1/√2 + ... + 1/√k -/
def rootSum : ℕ → ℝ
  | 0 => 0
  | k+1 => rootSum k + 1 / √((k:ℝ)+1)

lemma log_fraction {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ log (1+1/x) := by
  have h := log_le_sub_one_of_pos (show 0 < (1+1/x)⁻¹ by positivity)
  rw [log_inv,show (1+1/x)⁻¹ = 1 - 1/(x+1) by field_simp; ring] at h
  linarith

end
end Hood

namespace Hood.Watch
open Finset
noncomputable section
open Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] {n : ℕ}
  (G : Watch V E n)

/-- Watched points of v that are still free. -/
def left (F : Finset E) (v : V) := F ∩ G.pool v
/-- The sum H_x of the balances of the sets watching x. -/
def mass (Y : V → ℝ) (x : E) := ∑ v ∈ G.see x, Y v
variable {G} {F : Finset E} {x z : E} {v : V} {Y : V → ℝ}

omit [DecidableEq E] [DecidableEq V] in
lemma mass_pos (h : ∀ v, 0 < Y v) (u : (G.see x).Nonempty) :
    0 < G.mass Y x := sum_pos (fun v _ => h v) u

omit [DecidableEq E] [DecidableEq V] in
lemma mass_add (X : V → ℝ) : G.mass (fun v => Y v + X v) x =
    G.mass Y x + G.mass X x := sum_add_distrib

lemma mass_sum :
    ∑ z ∈ F, G.mass Y z = ∑ v ∈ (F.biUnion G.see), (G.left F v).card * Y v := by
  let U := F.biUnion G.see
  have one : ∀ z ∈ F, G.mass Y z = ∑ v ∈ U, if z ∈ G.pool v then Y v else 0 := by
    intro z hz
    rw [← sum_filter]
    have eq : U.filter (fun v => z ∈ G.pool v) = G.see z := by
      ext v
      rw [mem_filter, ← G.agrees]
      exact and_iff_right_of_imp fun hv => mem_biUnion.mpr ⟨z,hz,hv⟩
    rw [eq]; rfl
  rw [sum_congr rfl one,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have eq : F.filter (fun z => z ∈ G.pool v) = G.left F v := by
    ext z; simp [left]
  rw [eq]

end
end Hood.Watch

namespace Hood.Watch
open Finset
noncomputable section
open Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] {n : ℕ}
  (G : Watch V E n)

variable {G} {F : Finset E} {x z : E} {v : V} {Y : V → ℝ} {a : ℝ}

omit [DecidableEq V] in
lemma left_erase : G.left (F.erase x) v = (G.left F v).erase x := by
  ext z
  simp [left]

omit [DecidableEq V] in
lemma outside (hv : v ∉ G.see x) : G.left (F.erase x) v = G.left F v := by
  rw [left_erase,erase_eq_of_notMem]
  exact fun m => hv ((G.agrees v x).mpr (mem_inter.mp m).2)

omit [DecidableEq V] in
lemma inside (hx : x ∈ F) (hv : v ∈ G.see x) :
    (G.left F v).card = (G.left (F.erase x) v).card + 1 := by
  rw [left_erase]
  exact (card_erase_add_one (show x ∈ G.left F v from mem_inter.mpr ⟨hx,(G.agrees v x).mp hv⟩)).symm

end
end Hood.Watch

namespace Hood
open Real
noncomputable section

def base (n D : ℕ) : ℝ := 4 * ((D:ℝ)*n+1)^3
def limit (n D : ℕ) (a : ℝ) := log (base n D) + n*(D*a)

/-- The charge without the sum over free points. Here k is the number of free watched points,
y the balance, and k-1 is truncated at zero. -/
def paid (n : ℕ) (r a : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  2*r*(rootSum (n-1)-rootSum (k-1)) - (harm (n-1)-harm (k-1))/2 -
    r^2*log (y/a) + if k=0 then y else 0

lemma improved {s H : ℝ} (r : ℝ) (hs : 0 < s) (hp : 0 < H) :
    2*r*(1/√s) - (1/s)/2 - r^2 * log (1 + 1/(s*H)) ≤ H := by
  have fr : 1/(s*H+1/2) ≤ log (1+1/(s*H)) := by
    apply le_trans _ (le_log_one_add_of_nonneg (by positivity))
    apply le_of_eq
    field_simp
    ring
  have lg := mul_le_mul_of_nonneg_left fr (sq_nonneg r)
  have goal : 2*r*(1/√s) - (1/s)/2 - r^2*(1/(s*H+1/2)) ≤ H := by
    have rt := Real.sqrt_pos.mpr hs
    have eq : 2*r*(1/√s) = 2*r*√s/s := by
      field_simp
      rw [Real.sq_sqrt hs.le]
    rw [eq]
    field_simp
    nlinarith [sq_nonneg (r*√s - (s*H+1/2)), congrArg (fun u : ℝ => r^2*u) (Real.sq_sqrt hs.le)]
  linarith

lemma pay_step {a y H : ℝ} (n k : ℕ) (r : ℝ)
    (ha : 0 < a) (hy : 0 < y) (hm : y ≤ H) :
    paid n r a k (y + y/H/(k:ℝ)) ≤ paid n r a (k+1) y + H := by
  cases k with
  | zero =>
    simp [paid]
    linarith
  | succ k =>
    have hp := hy.trans_le hm
    have eq : (y+y/H/((k:ℝ)+1))/a = (y/a)*(1+1/(((k:ℝ)+1)*H)) := by
      field_simp
    rw [Nat.cast_add,Nat.cast_one]
    unfold paid
    simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte,add_zero]
    rw [eq,log_mul (by positivity) (by positivity),rootSum,harm]
    linarith [improved r (show (0:ℝ) < k+1 by positivity) hp]

def seed (n D : ℕ) (r : ℝ) := r^2 / ((D:ℝ)*n)
def cap (n D : ℕ) (r : ℝ) := log (base n D) + r^2
/-- The finite test for a given r. `Hood.Test` is the version with the best r. -/
def Good (n D : ℕ) (r : ℝ) :=
  log (base n D) + harm (n-1)/2 + r^2*log ((D:ℝ)*n) ≤ 2*r*rootSum (n-1)

lemma seed_pos {n D : ℕ} {r : ℝ} (hn : 0 < n) (hd : 0 < D) (hr : 0 < r) :
    0 < seed n D r := by unfold seed; positivity

lemma last_payment {D n : ℕ} {r y : ℝ} (hn : 0 < n) (hd : 0 < D)
    (hr : 0 < r) (hy : 0 < y) (ok : Good n D r) :
    cap n D r ≤ paid n r (seed n D r) 0 y := by
  have eq : y / seed n D r = (y/r^2)*((D:ℝ)*n) := by
    unfold seed; field_simp
  have lo := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < y/r^2 by positivity)) (sq_nonneg r)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)] at lo
  unfold Good at ok
  unfold cap paid
  rw [eq,log_mul (by positivity) (by positivity)]
  simp only [Nat.zero_sub,rootSum,harm,↓reduceIte]
  linarith
end
end Hood

namespace Hood.Watch
open Finset
noncomputable section
open Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] {n : ℕ}
  (G : Watch V E n)

/-- Increase of the balance of v when Maker takes x. The divisor counts points left after her move. -/
def raise (F : Finset E) (Y : V → ℝ) (x : E) (v : V) : ℝ :=
  if v ∈ G.see x then Y v / G.mass Y x / (G.left (F.erase x) v).card else 0
def nextY (F : Finset E) (Y : V → ℝ) (x : E) (v : V) :=
  Y v + G.raise F Y x v
/-- Probability of the proposal z. The value at z = x is the probability of a pass. -/
def prob (F : Finset E) (Y : V → ℝ) (x z : E) :=
  if z = x then 1 - ∑ t ∈ F.erase x, G.mass (G.raise F Y x) t
  else G.mass (G.raise F Y x) z

variable {G} {F : Finset E} {x z : E} {v : V} {Y : V → ℝ}

lemma raise_nn (h : ∀ v, 0 < Y v) : 0 ≤ G.raise F Y x v := by
  unfold raise
  split
  · rename_i hv
    have hp := mass_pos h (show (G.see x).Nonempty from ⟨v,hv⟩)
    have := h v
    positivity
  · exact le_rfl

lemma budget (h : ∀ v, 0 < Y v) :
    ∑ z ∈ F.erase x, G.mass (G.raise F Y x) z ≤ 1 := by
  rw [mass_sum]
  let U := (F.erase x).biUnion G.see
  let W := U ∪ G.see x
  let f (v : V) := ((G.left (F.erase x) v).card:ℝ) * G.raise F Y x v
  have sub : U ⊆ W := subset_union_left
  have bigger : ∑ v ∈ U, f v ≤ ∑ v ∈ W, f v :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mul_nonneg (by positivity) (raise_nn h))
  have ss : G.see x ⊆ W := subset_union_right
  have eq : ∑ v ∈ G.see x, f v = ∑ v ∈ W, f v :=
    sum_subset ss fun v _ hv => by simp [f,raise,hv]
  refine bigger.trans (eq.ge.trans ?_)
  by_cases u : (G.see x).Nonempty
  · have hp := mass_pos h u
    have one : ∀ v ∈ G.see x, f v ≤ Y v / G.mass Y x := by
      intro v hv
      unfold f raise
      rw [ite_eq_left hv]
      by_cases e : (G.left (F.erase x) v).card = 0
      · rw [e,Nat.cast_zero,zero_mul]
        exact (div_pos (h v) hp).le
      · rw [mul_div_cancel₀ _ (by exact_mod_cast e : ((G.left (F.erase x) v).card:ℝ) ≠ 0)]
    apply le_trans (sum_le_sum one)
    rw [← sum_div]
    exact (div_self hp.ne').le
  · rw [not_nonempty_iff_eq_empty.mp u,sum_empty];norm_num

lemma prob_nn (h : ∀ v, 0 < Y v) : 0 ≤ G.prob F Y x z := by
  unfold prob
  split
  · exact sub_nonneg.mpr (budget h)
  · exact sum_nonneg (fun _ _ => raise_nn h)

lemma prob_off (hz : z ≠ x) :
    G.prob F Y x z = G.mass (G.raise F Y x) z := ite_eq_right hz

lemma prob_total (hx : x ∈ F) :
    ∑ z ∈ F, G.prob F Y x z = 1 := by
  rw [← sum_erase_add _ _ hx]
  rw [sum_congr rfl (show ∀ z ∈ F.erase x, G.prob F Y x z = G.mass (G.raise F Y x) z from
    fun _ hz => prob_off (mem_erase.mp hz).1)]
  rw [prob,ite_eq_left rfl]
  ring
end
end Hood.Watch

namespace Hood.Watch
open Finset
noncomputable section
open Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] {n : ℕ}
  (G : Watch V E n)

/-- The charge of a set. -/
def bill (r a : ℝ) (F : Finset E) (Y : V → ℝ) (v : V) :=
  paid n r a (G.left F v).card (Y v) + ∑ z ∈ G.left F v, G.mass Y z

variable {G} {F : Finset E} {x z : E} {v : V} {Y : V → ℝ} {a : ℝ}

lemma paid_le (h : ∀ v, 0 < Y v) (ha : 0 < a) (hx : x ∈ F) (r : ℝ) (v : V) :
    paid n r a (G.left (F.erase x) v).card (G.nextY F Y x v) +
        ∑ z ∈ G.left (F.erase x) v, G.mass Y z ≤ G.bill r a F Y v := by
  unfold bill nextY raise
  split
  · rename_i hv
    have mem : x ∈ G.left F v := mem_inter.mpr ⟨hx,(G.agrees v x).mp hv⟩
    have eq : (∑ z ∈ G.left (F.erase x) v, G.mass Y z) + G.mass Y x =
        ∑ z ∈ G.left F v, G.mass Y z := by
      rw [left_erase,sum_erase_add _ _ mem]
    rw [inside hx hv,← eq]
    have step := pay_step n (G.left (F.erase x) v).card r ha (h v)
      (show Y v ≤ G.mass Y x from single_le_sum (f:=Y) (fun z _ => (h z).le) hv)
    linarith
  · rename_i hv
    rw [outside hv,add_zero]

lemma bill_le (h : ∀ v, 0 < Y v) (ha : 0 < a) (hx : x ∈ F) (r : ℝ) (v : V) :
    G.bill r a (F.erase x) (G.nextY F Y x) v ≤ G.bill r a F Y v +
      ∑ z ∈ G.left (F.erase x) v, G.prob F Y x z := by
  have eq : ∀ z ∈ G.left (F.erase x) v, G.mass (G.nextY F Y x) z =
      G.mass Y z + G.prob F Y x z := by
    intro z hz
    rw [prob_off (mem_erase.mp (mem_inter.mp hz).1).1]
    exact mass_add _
  unfold bill
  rw [sum_congr rfl eq,sum_add_distrib,← add_assoc]
  exact add_le_add_left (paid_le h ha hx r v) _

end
end Hood.Watch
