import Counts
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Valuation.Basic
open Polynomial Finset
namespace PrecisionGrid
variable {K : Type} [Field K]

/-- The standard lifted dyadic metric, expressed on ratios so the target is zero.
    The same center can be sampled repeatedly using distinct residue lifts. -/
structure Nodes (K : Type) [Field K] where
  v : AddValuation K (WithTop ℤ)
  point : Pt → K
  nz : ∀ x, point x ≠ 0
  sep : ∀ x y, x ≠ y →
    v ((point x - point y) / (-point y)) = ↑(delta x y)
  scale : ℤ → K
  scaled : ∀ i, v (scale i) = ↑i

variable (W : Nodes K)

def Invisible (ls : List Level) (F : K[X]) : Prop :=
  ∀ (x : Pt) (b : ℕ), (⟨x.1,b⟩ : Level) ∈ ls →
    ((b:ℤ) : WithTop ℤ) ≤ W.v (F.eval (W.point x))

def Determines (ls : List Level) (p d : ℕ) : Prop :=
  ∀ F : K[X], F.natDegree ≤ d → Invisible W ls F → ((p:ℤ) : WithTop ℤ) ≤ W.v (F.eval 0)

theorem injective : Function.Injective W.point := by
  intro x y h
  by_contra ne
  have he := W.sep x y ne
  rw [h,sub_self,zero_div,W.v.map_zero] at he
  exact WithTop.coe_ne_top he.symm

theorem prod_bound {S : Finset Pt} {f : Pt → K} {b : Pt → ℤ}
    (h : ∀ x ∈ S, (↑(b x) : WithTop ℤ) ≤ W.v (f x)) :
    (↑(∑ x ∈ S, b x) : WithTop ℤ) ≤ W.v (∏ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simp [W.v.map_one]
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha,W.v.map_mul,WithTop.coe_add]
    exact add_le_add (h _ (mem_insert_self ..)) (ih (fun x hx => h x (mem_insert_of_mem hx)))

noncomputable def block (y : Pt) : K[X] := (X-C (W.point y)) * C (-W.point y)⁻¹

theorem block_at (y : Pt) : (block W y).eval 0 = 1 := by
  simp [block, W.nz]

theorem block_eval (x y : Pt) :
    (↑(delta x y) : WithTop ℤ) ≤ W.v ((block W y).eval (W.point x)) := by
  simp only [block,eval_mul,eval_sub,eval_X,eval_C,← div_eq_mul_inv]
  by_cases h : x=y
  · rw [h,sub_self,zero_div,W.v.map_zero]; exact le_top
  · exact (W.sep _ _ h).symm.le

theorem fail {ls p d S} (cert : Certificate p false ls S) (hs : S.card ≤ d) :
    ¬ Determines W ls p d := by
  let e := (p:ℤ)-1
  let F := C (W.scale e) * ∏ x ∈ S, block W x
  have hd : F.natDegree ≤ d := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    refine (natDegree_prod_le _ _).trans ?_
    have ht : ∀ x ∈ S, (block W x).natDegree ≤ 1 := by
      intro x _
      unfold block
      apply natDegree_mul_le.trans
      simp
    exact (sum_le_sum ht).trans (by simpa using hs)
  have hf : Invisible W ls F := by
    intro x b hx
    have hi : (b:ℤ) ≤ e + ∑ y ∈ S, delta x y := by
      simp only [Certificate, Bool.false_eq_true, ite_false] at cert
      specialize cert x b hx
      unfold e; omega
    refine (WithTop.coe_le_coe.mpr hi).trans ?_
    unfold F
    rw [WithTop.coe_add,eval_mul,eval_C,eval_prod,W.v.map_mul,W.scaled]
    exact add_le_add le_rfl (prod_bound W (fun y _ => block_eval W x y))
  intro win
  have h0 := win F hd hf
  simp only [F,eval_mul,eval_C,eval_prod,block_at,prod_const_one,mul_one,W.scaled,
    WithTop.coe_le_coe] at h0
  unfold e at h0; omega

theorem recover_local {ls p d S} (cert : Certificate p true ls S) (hs : S.card = d+1) :
    ∀ F : K[X], F.natDegree ≤ d →
        (∀ x ∈ S, ∀ b : ℕ, (⟨x.1,b⟩ : Level) ∈ ls →
          ((b:ℤ) : WithTop ℤ) ≤ W.v (F.eval (W.point x))) →
        ((p:ℤ) : WithTop ℤ) ≤ W.v (F.eval 0) := by
  intro F hdeg hf
  have hd : F.degree < (S.card : WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    exact WithBot.coe_lt_coe.mpr (show F.natDegree < S.card by omega)
  have hid := Lagrange.eq_interpolate (v:=W.point) (s:=S) (injective W).injOn hd
  rw [hid,Lagrange.interpolate_apply,eval_finsetSum]
  apply W.v.map_le_sum
  intro x hx
  simp only [Certificate,ite_true] at cert
  obtain ⟨b,hmem,hb⟩ := cert x hx
  have hval : (p:ℤ) ≤ (b:ℤ) + ∑ y ∈ S.erase x, -delta x y := by
    rw [sum_neg_distrib,sum_erase_eq_sub hx (f:=delta x)]
    have he : delta x x = (x.1:ℤ)+1 := by simp [delta,hits]
    rw [he]; omega
  refine (WithTop.coe_le_coe.mpr hval).trans ?_
  rw [eval_mul,eval_C,W.v.map_mul,WithTop.coe_add]
  refine add_le_add (hf x hx b hmem) ?_
  rw [Lagrange.basis,eval_prod]
  apply prod_bound
  intro y hy
  have ne := (mem_erase.mp hy).1.symm
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,zero_sub]
  rw [show (W.point x - W.point y)⁻¹ * -W.point y =
      ((W.point x - W.point y) / -W.point y)⁻¹ by
        rw [inv_div,div_eq_mul_inv,mul_comm]]
  rw [W.v.map_inv,W.sep x y ne,WithTop.LinearOrderedAddCommGroup.coe_neg]

theorem origin_threshold {ls h} (hl : Ladder h ls) (p d : ℕ) :
    Determines W ls p d ↔ d < (solve p ls).total := by
  constructor
  · intro win
    by_contra! h
    obtain ⟨_,ha,hd⟩ := (sharp_threshold p d ls).1.mpr h
    obtain ⟨_,he,_,_,hc⟩ := allocate ha hl
    exact fail W hc (he.le.trans hd) win
  · intro h
    obtain ⟨_,ha,hd⟩ := (sharp_threshold p d ls).2.mpr h
    obtain ⟨_,he,_,_,hc⟩ := allocate ha hl
    exact fun F hF hf => recover_local W hc (he.trans hd) F hF (fun x _ => hf x)

end PrecisionGrid
