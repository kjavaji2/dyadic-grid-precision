import Correction
namespace PrecisionGrid

def deg (u M : ℕ) : ℕ := M*(D u u - 1)
def Wins (u M p : ℕ) (c : ℚ) : Prop :=
  ∃ t, Alloc p true (levels u p c u) t ∧ t.total = deg u M + 1

def cap (u M : ℕ) : ℚ := (deg u M:ℚ)/(D u u * A u)
def loss (u M : ℕ) : ℚ := (2*M+2*u+2:ℚ) / D u 0
def score (u M : ℕ) (c : ℚ) : ℚ := u*c/M
def Optimal (u M p : ℕ) (c : ℚ) : Prop :=
  0 ≤ c ∧ Wins u M p c ∧ ∀ r : ℚ, 0 ≤ r → Wins u M p r → c ≤ r

theorem win_iff (u M p : ℕ) (c : ℚ) :
    Wins u M p c ↔ deg u M < (run u p c u).total :=
  (sharp_threshold p _ _).2

theorem Astrict {u : ℕ} (hu : 0 < u) : 0 < A u := by
  have ht : (0:ℚ) < u := by exact_mod_cast hu
  unfold A; linarith only [small u,ht]

theorem cap_nonneg (u M : ℕ) : 0 ≤ cap u M :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Dpos _ _).le (Apos _))

theorem cap_eq {u : ℕ} (hu : 0 < u) (M : ℕ) :
    cap u M * D u u * A u = (deg u M:ℚ) := by
  rw [mul_assoc,cap, div_mul_cancel₀ _ (mul_pos (Dpos _ _) (Astrict hu)).ne']

theorem deg_eq (u M : ℕ) : (deg u M:ℚ) = M*((D u u:ℚ)-1) := by
  have h : 1 ≤ D u u := Nat.one_le_iff_ne_zero.mpr (by unfold D; positivity)
  rw [deg,Nat.cast_mul,Nat.cast_sub h,Nat.cast_one]

theorem cap_wins {u : ℕ} (hu : 0 < u) (M p : ℕ) :
    Wins u M p (cap u M) := by
  rw [win_iff]
  have hl := (lower u p u (cap u M)).2.2 hu
  rw [cap_eq hu M] at hl
  exact_mod_cast hl

theorem subcritical {u M p : ℕ} {c : ℚ} (hu : 0 < u) (hc : 0 ≤ c)
    (h : c ≤ cap u M - loss u M) :
    ∃ t, Alloc p false (levels u p c u) t ∧ t.total ≤ deg u M := by
  have hb : 2 * cap u M * A u ≤ 2 * M := by
    apply le_of_mul_le_mul_right _ (Dpos u u)
    have he := cap_eq hu M
    rw [deg_eq] at he
    linarith [Nat.cast_nonneg (α:=ℚ) M]
  have hg : 2*(M:ℚ) + 2*u + 2 ≤ (cap u M - c) * D u 0 := by
    apply (div_le_iff₀ (Dpos u 0)).mp
    change loss u M ≤ _
    linarith
  have ht := (upper u p u c (cap u M) (2*M) hc (cap_nonneg _ _) hb hg le_rfl).1
  rw [cap_eq hu M] at ht
  apply (sharp_threshold _ _ _).1.mpr
  exact_mod_cast ht

theorem bracket {u M p : ℕ} {c : ℚ} (hu : 0 < u) (h : Optimal u M p c) :
    cap u M - loss u M < c ∧ c ≤ cap u M := by
  refine ⟨?_,h.2.2 _ (cap_nonneg _ _) (cap_wins hu M p)⟩
  by_contra! hle
  exact (Nat.not_le.mpr ((win_iff _ _ _ _).mp h.2.1))
    ((sharp_threshold _ _ _).1.mp (subcritical (p:=p) hu h.1 hle))

theorem rounding (u k p : ℕ) (c : ℚ) (hc : 0 ≤ c) (hk : k ≤ u) :
    levels u p (⌊c*(D u u:ℚ)⌋₊ / (D u u:ℚ)) k = levels u p c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [levels,levels,ih (by omega)]
    have divs : D u k ∣ D u u := pow_dvd_pow _ (by omega)
    obtain ⟨v,hv⟩ := divs
    have hd := Dpos u u
    have hd' := Dpos u k
    have hq : (D u u:ℚ) = (D u k:ℚ)*v := by exact_mod_cast hv
    have hlo := Nat.floor_le (mul_nonneg hc hd.le)
    have hhi := Nat.floor_le (mul_nonneg hc hd'.le)
    have e : ⌊(⌊c*(D u u:ℚ)⌋₊:ℚ) / D u u * D u k⌋₊ = ⌊c*(D u k:ℚ)⌋₊ := by
      apply le_antisymm
      · exact Nat.floor_mono (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mpr hlo) hd'.le)
      · apply Nat.le_floor
        rw [div_mul_eq_mul_div, le_div_iff₀ hd,hq]
        have hfl : ⌊c*(D u k:ℚ)⌋₊ * v ≤ ⌊c*(D u u:ℚ)⌋₊ := by
          apply Nat.le_floor
          rw [Nat.cast_mul, hq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)
        have hg : (⌊c*(D u k:ℚ)⌋₊:ℚ) * v ≤ (⌊c*(D u u:ℚ)⌋₊:ℚ) := by exact_mod_cast hfl
        rw [hq] at hg
        linarith only [mul_le_mul_of_nonneg_right hg hd'.le]
    rw [e]

theorem exists_optimal {u : ℕ} (hu : 0 < u) (M p : ℕ) :
    ∃ c, Optimal u M p c := by
  classical
  have h : ∃ n : ℕ, Wins u M p ((n:ℚ) / D u u) := by
    refine ⟨⌊cap u M * D u u⌋₊,?_⟩
    unfold Wins
    rw [rounding u u p (cap u M) (cap_nonneg _ _) le_rfl]
    exact cap_wins hu M p
  refine ⟨((Nat.find h:ℕ):ℚ) / D u u,div_nonneg (Nat.cast_nonneg _) (Dpos _ _).le,
    Nat.find_spec h,?_⟩
  intro c hc hw
  have hn : Nat.find h ≤ ⌊c*D u u⌋₊ := by
    apply Nat.find_min' h
    unfold Wins
    rw [rounding u u p c hc le_rfl]
    exact hw
  apply (div_le_iff₀ (Dpos _ _)).mpr
  exact le_trans (Nat.cast_le.mpr hn) (Nat.floor_le (mul_nonneg hc (Dpos _ _).le))

end PrecisionGrid
