import Supplement.FullDegree.Binary
import Supplement.Recognition.LinearCount
import Supplement.Index.BinaryColumn
import Supplement.RankTwo.Coefficients

/-!
# Six letters in a binary symplectic four-space

Take the three nonzero vectors of each of two perpendicular
hyperbolic planes. Distinct letters of the same plane pair to
one. Letters in different planes are perpendicular.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.BinaryFour
open Module Submodule Polar Isometry FullDegree Recognition
open Equiv
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {D : Model K V} {x y z : V}

abbrev Triple (K : Type v) [Field K] := {a : K × K // a ≠ 0}
abbrev Letters (K : Type v) [Field K] := Bool × Triple K

theorem card [Finite K] (q : Nat.card K = 2) : Nat.card (Letters K) = 6 := by
  rw [Nat.card_prod,punctured,Nat.card_prod,q,Nat.card_eq_fintype_card,Fintype.card_bool]

theorem twice (q : Nat.card K = 2) (a : K) : a+a = 0 := by
  have n : -(1:K) = 1 := binary_one q (neg_ne_zero.mpr one_ne_zero)
  have e : -a = a := by rw [←neg_one_mul a,n,one_mul]
  exact (congrArg (a+·) e.symm).trans (add_neg_cancel _)

theorem same_plane (q : Nat.card K = 2) (P : Pair O) (a b : Triple K) (d : a ≠ b) :
    O.B (P.put a.val) (P.put b.val) = 1 := by
  let f := (O.B.right (P.put a.val)).comp P.put
  have r : LinearMap.range f ≠ ⊥ := by
    intro h
    apply a.property
    apply Pair.regular O.s
    intro v
    have m : f v = 0 := DFunLike.congr_fun (LinearMap.range_eq_bot.mp h) v
    have t := O.B.flip_zero (show O.B (P.put a.val) (P.put v) = 0 from m)
    rwa [P.equation,P.back] at t
  have l : (K ∙ a.val : Submodule K (K × K)) ≤ LinearMap.ker f :=
    (span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (binary_self O q _))
  have e : (K ∙ a.val : Submodule K (K × K)) = LinearMap.ker f := by
    apply Submodule.eq_of_le_of_finrank_eq l
    have j := Submodule.finrank_mono l
    have k := f.finrank_range_add_finrank_ker
    have p : finrank K (LinearMap.range f) ≠ 0 := mt Submodule.finrank_eq_zero.mp r
    rw [finrank_prod,finrank_self] at k
    rw [finrank_span_singleton a.property] at j ⊢
    omega
  apply binary_one q
  intro h
  apply Index.Linear.binary_off q b.property (fun t => d (Subtype.ext t))
  rw [e]
  exact LinearMap.mem_ker.mpr h

variable (P : Pair O) (R : Pair P.residual)

def point (i : Letters K) : V :=
  if i.1 then P.put i.2.val else (R.put i.2.val).val

theorem read (i : Letters K) :
    P.read (point P R i) = if i.1 then i.2.val else 0 := by
  unfold point
  split
  · exact P.back _
  rw [P.coords,left,right,mul_zero]
  rfl

theorem pairing (q : Nat.card K = 2) (i j : Letters K) :
    O.B (point P R i) (point P R j) =
      (if i.1 = j.1 then (1 : K) else 0) + (if i = j then 1 else 0) := by
  by_cases e : i = j
  · subst j
    rw [binary_self O q,if_pos rfl,if_pos rfl,twice q]
  rw [if_neg e,add_zero]
  have a (k : i.1 = j.1) : i.2 ≠ j.2 := fun t => e (Prod.ext k t)
  have b (u : K × K) (v : P.part.rest) : O.B (P.put u) v.val = 0 := by
    change O.B (u.1 • P.u + u.2 • P.v) v.val = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,left,right,mul_zero,mul_zero,zero_add]
  unfold point
  by_cases h : i.1 = j.1
  · rw [if_pos h,h]
    split
    · exact same_plane q P _ _ (a h)
    exact same_plane q R _ _ (a h)
  rw [if_neg h]
  split <;> split
  · exact False.elim (h (by simp_all))
  · exact b _ _
  · exact O.B.flip_zero (b _ _)
  exact False.elim (h (by simp_all))

end QIso.Supplement.BinaryFour
