import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/- Binary grid thresholds. Levels are stored from the outside in.
   The recursion processes the deepest level first. -/
namespace PrecisionGrid

def g : ℕ → ℕ → ℕ
| 0, n => n
| h+1, n => n + g h (n/2)

theorem g_ge (h n : ℕ) : n ≤ g h n := by cases h <;> simp [g]
theorem g_le (h n : ℕ) : g h n ≤ 2*n := by
  induction h generalizing n with
  | zero => simp [g]; omega
  | succ h ih => rw [g]; specialize ih (n/2); omega

theorem g_mono (h : ℕ) {m n : ℕ} (h₁ : m ≤ n) : g h m ≤ g h n := by
  induction h generalizing m n with
  | zero => exact h₁
  | succ h ih =>
    rw [g,g]
    exact Nat.add_le_add h₁ (ih (by omega))

theorem g_loss (h n : ℕ) : 2*n ≤ g h n + n/2^h + h := by
  induction h generalizing n with
  | zero => simp [g]; omega
  | succ h ih =>
    rw [g, pow_succ', ← Nat.div_div_eq_div_mul]
    specialize ih (n/2)
    omega

def need (h r : ℕ) : ℕ := Nat.find (show ∃ m, r ≤ g h m from ⟨r,g_ge h r⟩)
theorem need_le {h r n : ℕ} : need h r ≤ n ↔ r ≤ g h n := by
  unfold need
  exact ⟨fun a => le_trans (Nat.find_spec (show ∃ m, r ≤ g h m from ⟨r,g_ge h r⟩)) (g_mono h a), Nat.find_min' (show ∃ m, r ≤ g h m from ⟨r,g_ge h r⟩)⟩

structure State where
  total : ℕ
  debt : ℕ
  deriving Repr

def advance (s : State) (n : ℕ) : State :=
  ⟨s.total+n, s.debt+s.total+n⟩

structure Level where
  h : ℕ
  bits : ℕ

def solve (p : ℕ) : List Level → State
| [] => ⟨0,0⟩
| l::ls =>
  let s := solve p ls
  advance s (need l.h (l.bits+s.debt+1-p))

/-- An independent feasible allocation. Each level can spend any number of roots.
    The dual uses the same count for interpolation samples. -/
inductive Alloc (p : ℕ) (dual : Bool) : List Level → State → Prop
| nil : Alloc p dual [] ⟨0,0⟩
| cons {ls s} (l : Level) (n : ℕ) (tail : Alloc p dual ls s)
  (ok : if dual then (n = 0 ∨ g l.h (n-1) + p ≤ l.bits + s.debt)
                else l.bits + s.debt + 1 ≤ g l.h n + p) :
  Alloc p dual (l::ls) (advance s n)

theorem solve_alloc (p : ℕ) (dual : Bool) (ls : List Level) :
    Alloc p dual ls (solve p ls) := by
  induction ls with
  | nil => exact .nil
  | cons l ls ih =>
    rw [solve]
    refine .cons _ _ ih ?_
    let n := need l.h (l.bits+(solve p ls).debt+1-p)
    cases dual
    · simp only [Bool.false_eq_true, ite_false]
      have hh := (need_le (h:=l.h) (r:=l.bits+(solve p ls).debt+1-p) (n:=n)).mp le_rfl
      dsimp [n] at hh
      omega
    · simp only [ite_true]
      by_cases hz : n = 0
      · exact Or.inl hz
      · have hn : ¬ n ≤ n-1 := by omega
        unfold n at hn
        rw [need_le] at hn
        exact Or.inr (by omega)

/-- No feasible witness can use fewer roots. -/
theorem least {p ls s} (ha : Alloc p false ls s) :
    (solve p ls).total ≤ s.total ∧ (solve p ls).debt ≤ s.debt := by
  induction ha with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons ls s l n _ ok ih =>
    simp only [Bool.false_eq_true, ite_false] at ok
    have hn : need l.h (l.bits+(solve p ls).debt+1-p) ≤ n := need_le.mpr (by omega)
    simp only [solve, advance]
    constructor <;> omega

/-- No interpolation allocation can use more points. -/
theorem greatest {p ls s} (ha : Alloc p true ls s) :
    s.total ≤ (solve p ls).total ∧ s.debt ≤ (solve p ls).debt := by
  induction ha with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons ls s l n _ ok ih =>
    simp only [ite_true] at ok
    have hn : n ≤ need l.h (l.bits+(solve p ls).debt+1-p) := by
      by_contra! bad
      have hn' : need l.h (l.bits+(solve p ls).debt+1-p) ≤ n-1 := by omega
      rw [need_le] at hn'
      omega
    simp only [solve, advance]
    constructor <;> omega

theorem recover_prefix {p ls s} (ha : Alloc p true ls s) (k : ℕ) (hk : k ≤ s.total) :
    ∃ t, Alloc p true ls t ∧ t.total = k := by
  induction ha generalizing k with
  | nil => exact ⟨_, .nil, by simp at hk; simp [hk]⟩
  | @cons ls s l n tail ok ih =>
    by_cases h : k ≤ s.total
    · obtain ⟨t, ht, he⟩ := ih k h
      exact ⟨_, .cons l 0 ht (by simp), by simp [advance, he]⟩
    · simp only [advance] at hk
      simp only [ite_true] at ok
      refine ⟨_, .cons l (k-s.total) tail ?_, by simp only [advance]; omega⟩
      simp only [ite_true]
      have := g_mono l.h (show k-s.total-1 ≤ n-1 by omega)
      omega

theorem sharp_threshold (p d : ℕ) (ls : List Level) :
    ((∃ s, Alloc p false ls s ∧ s.total ≤ d) ↔ (solve p ls).total ≤ d) ∧
    ((∃ s, Alloc p true ls s ∧ s.total = d+1) ↔ d < (solve p ls).total) := by
  constructor
  · exact ⟨fun ⟨_,a,h⟩ => (least a).1.trans h,
          fun h => ⟨_,solve_alloc p false ls,h⟩⟩
  · exact ⟨fun ⟨_,a,h⟩ => by have := (greatest a).1; omega,
          fun h => recover_prefix (solve_alloc p true ls) (d+1) h⟩

end PrecisionGrid
