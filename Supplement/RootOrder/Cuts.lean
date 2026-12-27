import Supplement.RootOrder.Factor

/-!
# Intersecting tails read in opposite orders

The two tails at a cut intersect trivially. To read off
a shorter interval, split at its upper endpoint and
eliminate the late factor by this trivial intersection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
namespace PositiveOrder
variable (P : PositiveOrder C) [Finite G] [Finite K] [Finite F]
include P

theorem cut (i : Bool) {j : ℕ} (u : j ≤ 6) {x : G} (a : x ∈ C.tail i j)
    (b : x ∈ C.tail (!i) (6-j)) : x = 1 := by
  induction j generalizing x with
  | zero =>
    rw [Nat.sub_zero,C.empty_tail] at b
    exact mem_bot.mp b
  | succ j ih =>
    obtain ⟨y,k,z,v,h⟩ := P.factor (!i) (by omega : 6-(j+1) < 6) b
    rw [show 6-(j+1)+1=6-j by omega] at k
    rw [P.reverse (!i) (by omega : 6-(j+1) < 6),Bool.not_not,show 5-(6-(j+1))=j by omega] at v
    rw [←h] at a
    have r := ((C.tail i j).mul_mem_cancel_right (C.in_tail le_rfl (by omega) v)).mp
      (C.decreasing i (Nat.le_succ j) a)
    have w := ih (by omega) r k
    rw [w,one_mul] at a
    rw [←h,w,one_mul]
    exact P.separate i j a v

theorem divide (i : Bool) {a b : ℕ} (u : a ≤ b) (v : b ≤ 6) {x : G} (h : x ∈ C.tail i a) :
    ∃ y ∈ C.tail i b, ∃ z ∈ C.segment i a b, y*z = x := by
  induction b,u using Nat.le_induction with
  | base => exact ⟨x,h,1,one_mem _,mul_one _⟩
  | succ b l ih =>
    obtain ⟨y,r,z,t,m⟩ := ih (by omega)
    obtain ⟨g,e,w,f,d⟩ := P.factor i (by omega : b < 6) r
    refine ⟨g,e,w*z,(C.segment i a (b+1)).mul_mem (C.member l (Nat.lt_succ_self b) f)
      (C.segment_mono i le_rfl (Nat.le_succ b) t),?_⟩
    rw [←mul_assoc,d,m]

theorem intersection (i : Bool) {a b : ℕ} (u : a ≤ b) (v : b ≤ 6)
    {x : G} (h : x ∈ C.tail i a) (m : x ∈ C.tail (!i) (6-b)) :
    x ∈ C.segment i a b := by
  obtain ⟨y,r,z,t,e⟩ := P.divide i u v h
  have f : C.segment i a b ≤ C.tail (!i) (6-b) := by
    apply C.segment_le
    intro j _ l
    rw [P.reverse i (by omega : j < 6)]
    exact C.in_tail (by omega) (by omega)
  rw [←e] at m
  have d := P.cut i v r (((C.tail (!i) (6-b)).mul_mem_cancel_right (f t)).mp m)
  rwa [←e,d,one_mul]

end PositiveOrder

end QIso.Supplement.Hexagon
