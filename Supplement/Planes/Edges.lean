import Supplement.Planes.Elementary

/-!
# Both orientations of an edge
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace A2
open _root_.Matrix
variable {i j k l : Fin 3}

structure Test (A Y B : Subgroup G) : Prop where
  cross : ⁅Y,B⁆ = ⊥
  same : ⁅A,⁅A,B⁆⁆ = ⊥
  reverse : ⁅Y,⁅A,B⁆⁆ = B

variable (f : SL(3,K) →* G)

theorem first (p : i ≠ j) (q : j ≠ k) (r : i ≠ k) :
    Test (root f p) (root f p.symm) (root f q) := by
  refine ⟨idle _ _ _ p q.symm,?_,?_⟩
  · rw [chain _ _ _ r]
    exact idle _ _ _ p.symm r.symm
  rw [chain _ _ _ r,chain _ _ _ q]

theorem last (p : i ≠ j) (q : j ≠ k) (r : i ≠ k) :
    Test (root f q) (root f q.symm) (root f p) := by
  refine ⟨idle _ _ _ p.symm q,?_,?_⟩
  · rw [commutator_comm (root f q) (root f p),chain _ _ _ r]
    exact idle _ _ _ r.symm q.symm
  rw [commutator_comm (root f q) (root f p),chain _ _ _ r,commutator_comm,chain _ _ _ p]

def line (p : i ≠ j) (b : Bool) := if b then root f p else root f p.symm

theorem sides (p : i ≠ j) (q : j ≠ k) (r : i ≠ k) (b : Bool) :
    Test (line f p b) (line f p (!b)) (line f q b) ∧
    Test (line f q b) (line f q (!b)) (line f p b) := by
  cases b
  · exact ⟨last f q.symm p.symm r.symm,first f q.symm p.symm r.symm⟩
  exact ⟨first f p q r,last f p q r⟩

theorem left_ne : (0 : Fin 3) ≠ 1 := by decide
theorem right_ne : (1 : Fin 3) ≠ 2 := by decide
theorem ends_ne : (0 : Fin 3) ≠ 2 := by decide

def Pair (K : Type v) [Field K] (A B : Bool → Subgroup G) : Prop :=
  ∃ f : SL(3,K) →* G,
    (A = line f left_ne ∧ B = line f right_ne) ∨
    (B = line f left_ne ∧ A = line f right_ne)

theorem Pair.symm {A B : Bool → Subgroup G} (p : Pair K A B) : Pair K B A :=
  let ⟨u,h⟩ := p
  ⟨u,h.symm⟩

theorem Pair.test {A B : Bool → Subgroup G} (p : Pair K A B) (b : Bool) :
    Test (A b) (A (!b)) (B b) := by
  obtain ⟨u,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := p
  · exact (sides u left_ne right_ne ends_ne b).1
  exact (sides u left_ne right_ne ends_ne b).2

end A2

end QIso.Supplement.SimplyLaced
