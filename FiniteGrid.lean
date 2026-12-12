import Asymptotic
import Interpolation

namespace PrecisionGrid

theorem level_shape (u p : ℕ) (c : ℚ) (k : ℕ) :
    Ladder (u+1+k) (levels u p c k) := by
  induction k with
  | zero => exact .nil _
  | succ k ih => exact .next ih

variable {K : Type} [Field K] (W : Nodes K)

theorem price_iff (u M p : ℕ) (c : ℚ) :
    Determines W (levels u p c u) p (deg u M) ↔ Wins u M p c :=
  (origin_threshold W (level_shape u p c u) p (deg u M)).trans (win_iff u M p c).symm

/-- Optimal price in the lifted-value model of the dyadic grid, with explicit error.
    The numerator c is extra precision per unit of shell size. -/
theorem optimum_on_grid {u M : ℕ} (p : ℕ) (hu : 0 < u) (hm : 0 < M) :
    ∃ c : ℚ, 0 ≤ c ∧ Determines W (levels u p c u) p (deg u M) ∧
      (∀ r : ℚ, 0 ≤ r → Determines W (levels u p r u) p (deg u M) → c ≤ r) ∧
      cap u M - loss u M < c ∧ c ≤ cap u M ∧
      6 - 4/(u:ℚ) - 66/(u:ℚ)^2 ≤ score u M c ∧
      score u M c ≤ 6 - 4/(u:ℚ) + 7/(u:ℚ)^2 := by
  obtain ⟨c,hc,hl,hr⟩ := finite_correction (p:=p) hu hm
  obtain ⟨bl,br⟩ := bracket hu hc
  exact ⟨c,hc.1,(price_iff W _ _ _ _).mpr hc.2.1,
    fun r h₁ h₂ => hc.2.2 r h₁ ((price_iff W _ _ _ _).mp h₂),bl,br,hl,hr⟩

/-- Success needs the indicated number of scalar evaluations in total.
    Every chosen evaluation is of a requested center at its assigned precision. -/
theorem sparse_reads {ls h} (hl : Ladder h ls) (p d : ℕ)
    (hw : Determines W ls p d) :
    ∃ S : Finset Pt, S.card = d+1 ∧
      (∀ x ∈ S, ∃ b, (⟨x.1,b⟩ : Level) ∈ ls) ∧
      ∀ F : Polynomial K, F.natDegree ≤ d →
        (∀ x ∈ S, ∀ b : ℕ, (⟨x.1,b⟩ : Level) ∈ ls →
          ((b:ℤ) : WithTop ℤ) ≤ W.v (F.eval (W.point x))) →
        ((p:ℤ) : WithTop ℤ) ≤ W.v (F.eval 0) := by
  obtain ⟨_,ha,hd⟩ := (sharp_threshold _ _ _).2.mpr ((origin_threshold W hl p d).mp hw)
  obtain ⟨S,he,_,_,hc⟩ := allocate ha hl
  refine ⟨S,he.trans hd,?_,?_⟩
  · intro x hx
    simp only [Certificate,ite_true] at hc
    obtain ⟨b,hb,_⟩ := hc x hx
    exact ⟨b,hb⟩
  · exact recover_local W hc (he.trans hd)

end PrecisionGrid
#print axioms PrecisionGrid.sharp_threshold
#print axioms PrecisionGrid.origin_threshold
#print axioms PrecisionGrid.finite_correction
#print axioms PrecisionGrid.optimum_on_grid
#print axioms PrecisionGrid.sparse_reads
