import Threshold
namespace PrecisionGrid

theorem pow4_bound (u : ℕ) : (u:ℚ)^4 ≤ 21*2^u := by
  induction u with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 6
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with h|h|h|h|h|h <;> subst k <;> norm_num
    have hk' : (6:ℚ) ≤ k := by exact_mod_cast le_of_not_gt hk
    push_cast
    rw [pow_succ (2:ℚ) k]
    have ht := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ k+1)
      (show (k:ℚ)+1 ≤ 7/6*k by linarith) 4
    linarith only [ht,ih,show 0 ≤ (2:ℚ)^k by positivity]

theorem tail_bound (u : ℕ) : (u:ℚ)^2 * (1/4:ℚ)^u ≤ 1 := by
  rw [one_div_pow,mul_one_div,div_le_iff₀ (by positivity),one_mul]
  have hn : (u:ℚ) ≤ 2^u := by exact_mod_cast (Nat.lt_two_pow_self (n:=u)).le
  have h := pow_le_pow_left₀ (by positivity) hn 2
  rw [← pow_mul, Nat.mul_comm, pow_mul] at h
  norm_num at h
  exact h

theorem cap_identity {u M : ℕ} (hu : 0 < u) (hm : 0 < M) :
    score u M (cap u M) * A u = u * (1 - (1/4:ℚ)^u/2) := by
  have hM : (0:ℚ) < M := by exact_mod_cast hm
  have he := cap_eq hu M
  rw [deg_eq] at he
  have hp : (D u u:ℚ) = 2 * 4^u := by
    unfold D
    rw [show u+1+u = 1+2*u by omega,pow_add,pow_mul]
    push_cast
    norm_num
  rw [hp] at he
  rw [score,one_div_pow]
  field_simp
  linarith only [he]

def residue (u M : ℕ) (c : ℚ) := score u M c * u^2 - (6*u^2-4*(u:ℚ))

theorem cap_error {u M : ℕ} (hu : 0 < u) (hm : 0 < M) :
    -3 ≤ residue u M (cap u M) ∧ residue u M (cap u M) ≤ 7 := by
  have hp := Astrict hu
  have he := cap_identity hu hm
  let q := (1/4:ℚ)^u
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := small u
  have hq2 : (u:ℚ)^2*q ≤ 1 := tail_bound u
  have hu' : (1:ℚ) ≤ u := by exact_mod_cast hu
  have hA : (u:ℚ)/6 ≤ A u := by unfold A; linarith [small u]
  have hid : residue u M (cap u M) * A u =
      4*u*(1-q)/9 + 2*u^2*q/3 - (u:ℚ)^3*q/2 := by
    unfold residue
    rw [sub_mul,show score u M (cap u M) * u^2 * A u =
      (u:ℚ)^2 * (score u M (cap u M) * A u) by ring, he]
    unfold A q
    ring
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [hid]
    linarith only [hA, mul_nonneg (Nat.cast_nonneg (α:=ℚ) u) (sub_nonneg.mpr hq1),
      mul_nonneg (sq_nonneg (u:ℚ)) hq, mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg (α:=ℚ) u)]
  · apply le_of_mul_le_mul_right _ hp
    rw [hid]
    linarith only [hu',hA,hq2, mul_nonneg (Nat.cast_nonneg (α:=ℚ) u) hq,
      mul_nonneg (show (0:ℚ) ≤ u^3 by positivity) hq]

theorem loss_error {u M : ℕ} (hu : 0 < u) (hm : 0 < M) :
    score u M (loss u M) * u^2 ≤ 63 := by
  have hM : (0:ℚ) < M := by exact_mod_cast hm
  have hM1 : (1:ℚ) ≤ M := by exact_mod_cast hm
  have hu' : (1:ℚ) ≤ u := by exact_mod_cast hu
  have h : 2*(M:ℚ)+2*u+2 ≤ 6*u*M := by nlinarith
  have hd : (D u 0:ℚ) = 2 * 2^u := by
    unfold D; rw [Nat.add_zero, pow_succ']; push_cast; rfl
  rw [score,loss,hd]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ u^3 by positivity),
    mul_le_mul_of_nonneg_right (pow4_bound u) hM.le]

/-- Explicit, uniform version of C = 6 - 4/u + O(1/u^2).
    No growth assumption on M beyond positivity. -/
theorem finite_correction {u M p : ℕ} (hu : 0 < u) (hm : 0 < M) :
    ∃ c, Optimal u M p c ∧
      6 - 4/(u:ℚ) - 66/(u:ℚ)^2 ≤ score u M c ∧
      score u M c ≤ 6 - 4/(u:ℚ) + 7/(u:ℚ)^2 := by
  obtain ⟨c,hc⟩ := exists_optimal hu M p
  have hM : (0:ℚ) < M := by exact_mod_cast hm
  have hu' : (0:ℚ) < u := by exact_mod_cast hu
  obtain ⟨hl,hr⟩ := bracket hu hc
  have hs : score u M (cap u M) - score u M (loss u M) ≤ score u M c := by
    unfold score; rw [← sub_div,← mul_sub]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl.le hu'.le) hM.le
  have ht : score u M c ≤ score u M (cap u M) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hu'.le) hM.le
  obtain ⟨h1,h2⟩ := cap_error hu hm
  unfold residue at h1 h2
  refine ⟨c,hc,?_,?_⟩
  · field_simp
    linarith only [h1,loss_error hu hm,mul_le_mul_of_nonneg_right hs (sq_nonneg (u:ℚ))]
  · field_simp
    linarith only [h2,mul_le_mul_of_nonneg_right ht (sq_nonneg (u:ℚ))]

end PrecisionGrid
