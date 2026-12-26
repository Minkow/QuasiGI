import Supplement.SmallDegree.Recurrence
import Supplement.SmallDegree.Prime

/-!
# When a plane meets only one level away from zero

In odd characteristic the parallelogram identity forces the common
value to be zero. At width one the entire plane is totally singular.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

theorem parallelogram {x y : V} (o : (2 : K) ≠ 0)
    (a : Same O (x+y) y) (b : Same O (x+(-1 : K)•y) y) : Singular O x := by
  constructor
  · have s := a.1
    have t := b.1
    rw [O.B.add_left,O.B.add,O.B.add] at s
    rw [O.B.add_left,O.B.add,O.B.add,O.B.scale,O.B.scale,
      O.B.scale_left,O.B.scale_left,map_neg,map_one] at t
    apply (mul_eq_zero.mp (show 2*O.B x x = 0 by linear_combination s + t)).resolve_left o
  cases m : O.marked with
  | false => rw [(O.plain m).1]; rfl
  | true =>
    have s := a.2
    have t := b.2
    rw [(O.extra m).2.2] at s
    rw [(O.extra m).2.2,q_scale,O.B.scale] at t
    exact (mul_eq_zero.mp (show 2*O.q x = 0 by linear_combination s + t)).resolve_left o

theorem one_level [Finite V] [Finite K] (o : (2 : K) ≠ 0) {A : AddSubgroup V}
    (a : Nat.card K < Nat.card A) (w : width O = 1)
    (h : ∀ x ∈ A, x ≠ 0 → ∀ y ∈ A, y ≠ 0 → Same O x y) :
    (∀ x ∈ A, ∀ y ∈ A, O.B x y = 0) ∧ ∀ x ∈ A, O.q x = 0 := by
  have sing (x : V) (m : x ∈ A) : Singular O x := by
    have t : ¬ (A : Set V) ⊆ (K ∙ x : Submodule K V) := by
      intro j
      have r := Nat.card_le_card_of_injective (Set.inclusion j) (Set.inclusion_injective j)
      change Nat.card A ≤ Nat.card (K ∙ x : Submodule K V) at r
      rw [Module.natCard_eq_pow_finrank (K := K) (V := (K ∙ x : Submodule K V))] at r
      exact a.not_ge (r.trans ((Nat.pow_le_pow_right Nat.card_pos (size_line K x)).trans_eq
        (pow_one _)))
    obtain ⟨y,l,n⟩ := Set.not_subset.mp t
    have k : y ≠ 0 := fun r => n (r.symm ▸ Submodule.zero_mem _)
    have p : x+y ≠ 0 := fun r => n (mem_span_singleton.mpr
      ⟨-1,by rw [neg_one_smul]; exact neg_eq_of_add_eq_zero_right r⟩)
    have q : x+(-1 : K)•y ≠ 0 := by
      rw [neg_one_smul,←sub_eq_add_neg,Ne,sub_eq_zero]
      exact fun r => n (mem_span_singleton.mpr ⟨1,by rw [one_smul,r]⟩)
    exact parallelogram o (h _ (A.add_mem m l) p y l k)
      (h _ (by rw [neg_one_smul]; exact A.add_mem m (A.neg_mem l)) q y l k)
  have orth (x : V) (m : x ∈ A) (y : V) (l : y ∈ A) : O.B x y = 0 := by
    have v := sing _ (A.add_mem m l)
    have c : Admissible O (O.B x y) := by
      constructor
      · have g := v.1
        rw [O.B.add_left,O.B.add,O.B.add,(sing x m).1,(sing y l).1,O.swap x y,
          zero_add,add_zero,←sub_eq_add_neg] at g
        exact sub_eq_zero.mp g
      intro e
      have g := v.2
      rwa [(O.extra e).2.2,(sing x m).2,(sing y l).2,zero_add,zero_add] at g
    haveI : Subsingleton (Parameters O) := (Nat.card_eq_one_iff_unique.mp w).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨_,c⟩ : Parameters O) ⟨0,zero_admissible O⟩)
  exact ⟨orth,fun x m => (sing x m).2⟩

theorem single_level [Finite V] [Finite K] (o : (2 : K) ≠ 0) {U : Submodule K V}
    (d : 2 ≤ finrank K U) (w : width O = 1)
    (h : ∀ x ∈ U, x ≠ 0 → ∀ y ∈ U, y ≠ 0 → Same O x y) : Totally O U := by
  have l : Nat.card K < Nat.card U := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := U)]
    exact (pow_one _).symm.trans_lt
      (Nat.pow_lt_pow_right Finite.one_lt_card (show 1 < finrank K U by omega))
  exact one_level o (A := U.toAddSubgroup) l w h

end QIso.Supplement.SmallDegree
