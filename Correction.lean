import Grid
namespace PrecisionGrid

/-- Normalized continuous solution after k shells. -/
def A (k : ℕ) : ℚ := k/6 + (1 - (1/4:ℚ)^k)/9
def B (k : ℕ) : ℚ := k/3 - (1 - (1/4:ℚ)^k)/9
theorem recA (k : ℕ) : 2*A (k+1) = A k + (1+B k)/2 := by
  unfold A B; push_cast; rw [pow_succ]; ring
theorem recB (k : ℕ) : 2*B (k+1) = B k + A k + (1+B k)/2 := by
  unfold A B; push_cast; rw [pow_succ]; ring
theorem small (k : ℕ) : (1/4:ℚ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem Apos (k : ℕ) : 0 ≤ A k := by
  unfold A; have := small k; have : (0:ℚ) ≤ k := by positivity
  linarith
theorem Bpos (k : ℕ) : 0 ≤ B k := by
  cases k with
  | zero => norm_num [B]
  | succ k =>
    unfold B; push_cast
    have h : (0:ℚ) ≤ k := by positivity
    have h' : 0 ≤ (1/4:ℚ)^(k+1) := by positivity
    linarith
theorem Amono : Monotone A := by
  apply monotone_nat_of_le_succ
  intro k
  unfold A; push_cast; rw [pow_succ]
  have h : 0 ≤ (1/4:ℚ)^k := by positivity
  linarith

def D (u k : ℕ) := (2:ℕ)^(u+1+k)
theorem stepD (u k : ℕ) : (D u (k+1):ℚ) = 2*D u k := by
  unfold D; rw [← Nat.add_assoc, pow_succ']; push_cast; rfl
theorem Dpos (u k : ℕ) : (0:ℚ) < D u k := by unfold D; positivity

/-- At price c all balls in a shell of size D offer p + floor(cD) bits. -/
def levels (u p : ℕ) (c : ℚ) : ℕ → List Level
| 0 => []
| k+1 => ⟨u+1+k,p + ⌊c*(D u k:ℚ)⌋₊⟩ :: levels u p c k

def run (u p : ℕ) (c : ℚ) (k : ℕ) := solve p (levels u p c k)
theorem step (u p k : ℕ) (c : ℚ) :
    run u p c (k+1) =
      advance (run u p c k)
        (need (u+1+k) (⌊c*(D u k:ℚ)⌋₊+(run u p c k).debt+1)) := by
  unfold run; rw [levels, solve]
  congr 2
  dsimp; omega

theorem lower (u p k : ℕ) (c : ℚ) :
    c * D u k * A k ≤ ((run u p c k).total:ℚ) ∧
    c * D u k * B k ≤ ((run u p c k).debt:ℚ) ∧
    (0 < k → c * D u k * A k < ((run u p c k).total:ℚ)) := by
  induction k with
  | zero => norm_num [A,B,run,levels,solve]
  | succ k ih =>
    let r := ⌊c*(D u k:ℚ)⌋₊+(run u p c k).debt+1
    let n := need (u+1+k) r
    have hn : r ≤ 2*n := le_trans (need_le.mp (le_refl n)) (g_le _ _)
    have hn' : (⌊c*(D u k:ℚ)⌋₊:ℚ)+(run u p c k).debt+1 ≤ 2*(n:ℚ) := by
      exact_mod_cast hn
    have hz : c*D u k*(1+B k)/2 < (n:ℚ) := by
      linarith only [hn', Nat.lt_floor_add_one (c*(D u k:ℚ)), ih.2.1]
    have ha : c*(2*D u k)*A (k+1) < (run u p c k).total+(n:ℚ) := by
      linarith only [ih.1, hz, congrArg (fun z => c*D u k*z) (recA k)]
    have hb : c*(2*D u k)*B (k+1) ≤
        (run u p c k).debt+(run u p c k).total+(n:ℚ) := by
      linarith only [ih.1, ih.2.1, hz, congrArg (fun z => c*D u k*z) (recB k)]
    rw [step, stepD]
    simp only [advance, Nat.cast_add]
    exact ⟨ha.le,hb, fun _ => ha⟩


theorem shell_bound (h : ℕ) (D m c z : ℚ) (X : ℕ)
    (hd : D = ((2^h : ℕ):ℚ)) (hc : 0 ≤ c) (hz : 0 ≤ z) (hm : z ≤ m * D)
    (hx : c*D+X+m+h+2 ≤ 2*z) :
    (need h (⌊c*D⌋₊+X+1):ℚ) ≤ z := by
  have hd' : 0 < D := by rw [hd]; positivity
  let n := ⌊z⌋₊
  have hn : (n:ℚ) ≤ z := Nat.floor_le hz
  have hg : (↑(n/2^h):ℚ) ≤ m := by
    apply le_of_mul_le_mul_right _ hd'
    have ht : (↑(n/2^h):ℚ)*D ≤ (n:ℚ) := by
      rw [hd]; exact_mod_cast Nat.div_mul_le_self n (2^h)
    exact ht.trans (hn.trans hm)
  have hl : 2*(n:ℚ) ≤ (g h n:ℚ) + (↑(n/2^h):ℚ) + h := by exact_mod_cast g_loss h n
  have nf : z < (n:ℚ)+1 := Nat.lt_floor_add_one _
  have hh : (⌊c*D⌋₊:ℚ)+(X:ℚ) < (g h n:ℚ) := by
    linarith only [Nat.floor_le (mul_nonneg hc hd'.le),nf,hg,hl,hx]
  have hi : ⌊c*D⌋₊ + X < g h n := by exact_mod_cast hh
  exact le_trans (Nat.cast_le.mpr (need_le.mpr (Nat.succ_le_of_lt hi))) hn

theorem upper (u p k : ℕ) (c s m : ℚ) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hbudget : 2*s*A u ≤ m)
    (hgap : m + 2*u + 2 ≤ (s-c)*D u 0) (hk : k ≤ u) :
    ((run u p c k).total:ℚ) ≤ s * D u k * A k ∧
    ((run u p c k).debt:ℚ) ≤ s * D u k * B k := by
  induction k with
  | zero => norm_num [A,B,run,levels,solve]
  | succ k ih =>
    specialize ih (by omega)
    let z := s * D u k * (1+B k) / 2
    have hd := Dpos u k
    have hz : 0 ≤ z := by have := Bpos k; unfold z; positivity
    have hm : z ≤ m * D u k := by
      have ha := mul_le_mul_of_nonneg_left (Amono hk) hs
      have hb := mul_nonneg hs (Apos k)
      have hw : s*(1+B k)/2 ≤ m := by
        linarith only [ha,hb,hbudget,congrArg (fun w => s*w) (recA k)]
      unfold z
      linarith only [mul_le_mul_of_nonneg_right hw hd.le]
    have hm0 := le_trans (mul_nonneg (mul_nonneg (by norm_num) hs) (Apos u)) hbudget
    have hsc : 0 ≤ s-c := by
      by_contra! bad
      have := mul_neg_of_neg_of_pos bad (Dpos u 0)
      linarith
    have hD : (D u 0:ℚ) ≤ D u k := by
      exact_mod_cast (show D u 0 ≤ D u k from Nat.pow_le_pow_right (by decide) (by omega))
    have hh : (↑(u+1+k):ℚ) ≤ 2*u := by exact_mod_cast (show u+1+k ≤ 2*u by omega)
    have hx : c*D u k+(run u p c k).debt+m+(↑(u+1+k):ℚ)+2 ≤ 2*z := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_left hD hsc, hgap, ih.2, hh]
    have hn := shell_bound (u+1+k) (D u k) m c z (run u p c k).debt rfl hc hz hm hx
    unfold z at hn
    rw [step,stepD]
    simp only [advance,Nat.cast_add]
    constructor
    · linarith only [ih.1, hn, congrArg (fun w => s*D u k*w) (recA k)]
    · linarith only [ih.1, ih.2, hn, congrArg (fun w => s*D u k*w) (recB k)]

end PrecisionGrid
