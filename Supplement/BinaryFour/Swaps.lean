import Supplement.BinaryFour.Lifts
import Supplement.SmallDegree.Central

/-!
# Every transposition lifts to a transvection

For letters in different triples the transvection has a
nonzero common offset. The formulas for both types of pairs
differ precisely by this constant.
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

variable (P : Pair O) (R : Pair P.residual)

theorem parity (q : Nat.card K = 2) (i j k : Bool) :
    (if i = k then (1 : K) else 0) + (if j = k then 1 else 0) =
      if i = j then 0 else 1 := by
  by_cases t : i = j
  · rw [if_pos t,t,twice q]
  rw [if_neg t]
  by_cases a : i = k
  · rw [if_pos a,if_neg (fun b => t (a.trans b.symm)),add_zero]
  have b : j = k := by
    by_contra h
    exact t (((Nat.card_eq_two_iff' k).mp (by rw [Nat.card_eq_fintype_card,Fintype.card_bool])).unique a h)
  rw [if_neg a,if_pos b,zero_add]

theorem cancel (q : Nat.card K = 2) (x : V) : x + x = 0 := by
  simpa only [add_smul,one_smul,zero_smul] using congrArg (· • x) (twice q 1)

theorem swap_vector (q : Nat.card K = 2) (i j k : Letters K) (d : i ≠ j) :
    point P R k + ((if i = k then (1 : K) else 0) + (if j = k then 1 else 0)) •
      (point P R i + point P R j) = point P R (swap i j k) := by
  by_cases u : i = k
  · subst k
    rw [swap_apply_left,if_pos rfl,if_neg d.symm,add_zero,one_smul,←add_assoc,
      cancel q,zero_add]
  by_cases v : j = k
  · subst k
    rw [swap_apply_right,if_pos rfl,if_neg d,zero_add,one_smul,add_comm (point P R i),
      ←add_assoc,cancel q,zero_add]
  rw [swap_apply_of_ne_of_ne (Ne.symm u) (Ne.symm v),if_neg u,if_neg v,zero_add,zero_smul,add_zero]

theorem transposition [Finite V] (q : Nat.card K = 2) (flat : Flat O)
    (i j : Letters K) (d : i ≠ j) : ∃ g : fullGroup O, Lifts P R g (swap i j) := by
  let x := point P R i + point P R j
  obtain ⟨g,m,h⟩ := (SmallDegree.all_admit P flat 1).realize (flat x)
  refine ⟨⟨g,m⟩,(if i.1 = j.1 then (0 : K) else 1) • x,fun k => ?_⟩
  change g _ = _
  rw [h,one_mul]
  unfold x
  rw [O.B.add_left,pairing P R q,pairing P R q,add_add_add_comm,parity q,
    add_smul,add_comm (_ • _),←add_assoc,swap_vector P R q i j k d]

theorem onto [Finite V] [Finite K] (q : Nat.card K = 2) (flat : Flat O) :
    Function.Surjective (act P R) := by
  intro f
  have h : ∃ g : fullGroup O, Lifts P R g f := by
    induction f using Perm.swap_induction_on with
    | one => exact ⟨1,identity P R⟩
    | swap_mul f i j d ih =>
      obtain ⟨g,m⟩ := ih
      obtain ⟨k,n⟩ := transposition P R q flat i j d
      exact ⟨k*g,n.mul m⟩
  obtain ⟨g,m⟩ := h
  let a : group P R := ⟨g,f,m⟩
  exact ⟨a,(acts P R a).unique m⟩

end QIso.Supplement.BinaryFour
