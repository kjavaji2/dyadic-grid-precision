import Grid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
namespace PrecisionGrid
def hits (h t j : ℕ) : ℕ :=
  ∑ k ∈ range (h+1), if j % 2^k = t % 2^k then 1 else 0

theorem g_sum (h n : ℕ) : g h n = ∑ k ∈ range (h+1), n/2^k := by
  induction h generalizing n with
  | zero => simp [g]
  | succ h ih =>
    rw [g, ih, sum_range_succ' _ (h+1)]
    simp_rw [Nat.div_div_eq_div_mul, pow_succ' (2:ℕ)]
    simp [add_comm]

def fiber (m n t : ℕ) := (range n).filter (fun j => j % m = t % m)
theorem fiber_low (m n t : ℕ) (hm : 0 < m) : n/m ≤ (fiber m n t).card := by
  rw [← card_range (n/m)]
  apply card_le_card_of_injOn (fun k => t%m+m*k)
  · intro k hk
    have h1 : (k+1)*m ≤ n := (Nat.le_div_iff_mul_le hm).mp (mem_range.mp hk)
    have h2 := Nat.mod_lt t hm
    rw [Nat.succ_mul,Nat.mul_comm k m] at h1
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), by simp⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)

theorem fiber_high (m n t : ℕ) (_hm : 0 < m) :
    (fiber m n t).card ≤ (n-1)/m+1 := by
  rw [← card_range ((n-1)/m+1)]
  apply card_le_card_of_injOn (fun k => k/m)
  · intro k hk
    obtain ⟨hk,_⟩ := mem_filter.mp hk
    have := mem_range.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro i hi j hj he
    change i/m = j/m at he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    calc
      i = i%m+m*(i/m) := (Nat.mod_add_div _ _).symm
      _ = j%m+m*(j/m) := by rw [he,hi',hj']
      _ = j := Nat.mod_add_div _ _

theorem sum_hits (h n t : ℕ) :
    ∑ j ∈ range n, hits h t j = ∑ k ∈ range (h+1), (fiber (2^k) n t).card := by
  unfold hits fiber
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter]; simp

theorem hits_min (h n t : ℕ) : g h n ≤ ∑ j ∈ range n, hits h t j := by
  rw [g_sum, sum_hits]
  exact sum_le_sum fun _ _ => fiber_low _ _ _ (by positivity)

theorem hits_max (h n t : ℕ) :
    ∑ j ∈ range n, hits h t j ≤ g h (n-1) + (h+1) := by
  rw [sum_hits, g_sum]
  have h₀ := sum_le_sum (s := range (h+1))
    (fun k _ => fiber_high (2^k) n t (by positivity))
  simpa [sum_add_distrib] using h₀

abbrev Pt := ℕ × ℕ
def delta (x y : Pt) : ℤ :=
  if x.1 = y.1 then hits x.1 x.2 y.2 else if y.1 < x.1 then (y.1:ℤ)-x.1 else 0
def toPt (h : ℕ) : ℕ ↪ Pt := ⟨Prod.mk h, fun _ _ he => (Prod.mk.inj he).2⟩
@[simp] theorem toPt_app (h i : ℕ) : toPt h i = (h,i) := rfl
def row (h n : ℕ) : Finset Pt :=
  (range n).map (toPt h)
@[simp] theorem row_mem {x : Pt} {h n : ℕ} : x ∈ row h n ↔ x.1 = h ∧ x.2 < n := by
  rcases x with ⟨a,b⟩
  simp [row, eq_comm, and_comm]
@[simp] theorem row_card (h n : ℕ) : (row h n).card = n := by simp [row]
theorem row_sum {h : ℕ} (n : ℕ) {x : Pt} (hx : x.1 = h) :
    ∑ y ∈ row h n, delta x y = ↑(∑ j ∈ range n, hits h x.2 j) := by
  rw [row, sum_map, Nat.cast_sum]; simp [delta,hx]
theorem row_zero {h : ℕ} (n : ℕ) {x : Pt} (hx : x.1 < h) :
    ∑ y ∈ row h n, delta x y = 0 := by
  apply sum_eq_zero
  intro y hy
  simp [delta,(row_mem.mp hy).1,hx.ne,not_lt.mpr hx.le]

/-- Height bound on the next unused row. -/
inductive Ladder : ℕ → List Level → Prop
| nil (h) : Ladder h []
| next {h ls b} : Ladder h ls → Ladder (h+1) (⟨h,b⟩::ls)

theorem ladder_lt {h ls} (hl : Ladder h ls) {l} (hm : l ∈ ls) : l.h < h := by
  induction hl with
  | nil => simp at hm
  | next _ ih =>
    rcases List.mem_cons.mp hm with rfl|hh
    · simp
    · exact Nat.lt_succ_of_lt (ih hh)

def Certificate (p : ℕ) (dual : Bool) (ls : List Level) (S : Finset Pt) : Prop :=
  if dual then ∀ x ∈ S, ∃ b, (⟨x.1,b⟩ : Level) ∈ ls ∧
    (∑ y ∈ S, delta x y) + p ≤ (b:ℤ) + x.1 + 1
  else ∀ (x : Pt) b, (⟨x.1,b⟩ : Level) ∈ ls →
    (b:ℤ) + 1 ≤ (∑ y ∈ S, delta x y) + p

theorem allocate {p dual ls s} (ha : Alloc p dual ls s) {h} (hl : Ladder h ls) :
    ∃ S : Finset Pt, S.card = s.total ∧ (∀ x ∈ S, x.1 < h) ∧
      (∑ x ∈ S, ((h:ℤ)-x.1)) = s.debt ∧ Certificate p dual ls S := by
  induction ha generalizing h with
  | nil => exact ⟨∅, by cases dual <;> simp [Certificate]⟩
  | @cons ls s l n _ ok ih =>
    cases hl with
    | @next h _ b tail =>
      obtain ⟨S,ht,hm,hd,hc⟩ := ih tail
      have dis : Disjoint S (row h n) := by
        apply disjoint_left.mpr
        exact fun x hx hr => (hm x hx).ne (row_mem.mp hr).1
      have inner (x : Pt) (hx : x.1 = h) : ∑ y ∈ S, delta x y = -(s.debt:ℤ) := by
        rw [← hd, ← sum_neg_distrib]
        apply sum_congr rfl
        intro y hy
        simp [delta,hx,(hm y hy).ne',(hm y hy)]
      refine ⟨S ∪ row h n,?_,?_,?_,?_⟩
      · simp [card_union_of_disjoint dis,ht,advance]
      · intro x hx
        rcases mem_union.mp hx with h₁|h₂
        · exact Nat.lt_succ_of_lt (hm x h₁)
        · simp [(row_mem.mp h₂).1]
      · rw [sum_union dis]
        have de : (∑ x ∈ S, ((↑(h+1:ℕ):ℤ)-x.1)) =
            ∑ x ∈ S, (((h:ℤ)-x.1)+1) := by
          apply sum_congr rfl; intros; push_cast; ring
        rw [de,sum_add_distrib,hd]
        simp [row,sum_map,advance,ht] ; ring
      · cases dual <;> simp only [Certificate, Bool.false_eq_true, ite_true, ite_false] at hc ok ⊢
        · intro x r hr
          rw [sum_union dis]
          rcases List.mem_cons.mp hr with he|he
          · have hx := (Level.mk.inj he).1
            have hb := (Level.mk.inj he).2
            rw [inner _ hx,row_sum _ hx]
            have hy := hits_min h n x.2
            omega
          · rw [row_zero _ (ladder_lt tail he)]
            exact by simpa using hc x r he
        · intro x hx
          rcases mem_union.mp hx with h₁|h₂
          · obtain ⟨r,hr,hh⟩ := hc x h₁
            exact ⟨r,List.mem_cons_of_mem _ hr,by rw [sum_union dis,row_zero _ (hm x h₁)]; simpa⟩
          · obtain ⟨hx,hj⟩ := row_mem.mp h₂
            refine ⟨b,by simp [hx],?_⟩
            rw [sum_union dis,inner _ hx,row_sum _ hx]
            have hy := hits_max h n x.2
            omega
end PrecisionGrid
