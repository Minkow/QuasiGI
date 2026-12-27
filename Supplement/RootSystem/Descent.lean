import Supplement.RootSystem.Positive
import Supplement.RootSystem.Deletion

/-!
# Positions distinct from the positive group contain a negative simple group

Shortening either exhibits a negative simple group or
removes two letters. A diagonal preserves both signs at each
simple pair, so the second case is suitable for induction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

namespace Chart
variable (D : Chart P R) [Fintype R]

theorem descent (l : List I) :
    word P l ∈ torus P ∨ ∃ i, P.neg i ≤ move (word P l) D.U := by
  match l with
  | [] => exact Or.inl (one_mem _)
  | i::l =>
    rcases D.shorten i l with ⟨y,e⟩|⟨k,b,t,m,e⟩
    · exact Or.inr ⟨i,e ▸ move_le (word P (i::l)) (D.root y)⟩
    rw [e]
    rcases descent k with h|⟨j,u⟩
    · exact Or.inl ((torus P).mul_mem m h)
    right
    have v := move_le t u
    rw [negative_fixed m j,←move_mul] at v
    exact ⟨j,v⟩
termination_by l.length

theorem torus_normalizes : torus P ≤ D.U.normalizer := by
  intro g h
  apply move_iff.mp
  apply le_antisymm (D.move_block g ?_)
  · apply D.block_le
    intro x m
    have a := move_le g (D.root x)
    rwa [D.fixes x h] at a
  intro x m
  rw [D.fixes x h]
  exact D.root x

theorem detect {l : List I} (a : move (word P l) D.U ≠ D.U) :
    ∃ i, P.neg i ≤ move (word P l) D.U :=
  (D.descent l).resolve_left fun h => a (move_iff.mpr (D.torus_normalizes h))

variable [Finite G] [∀ i, Finite (K i)] (p : ℕ) [∀ i, CharP (K i) p]
omit [Fintype R] [Finite G] in
theorem exclusive {H : Subgroup G} (b : IsPGroup p H) (i : I) (a : P.pos i ≤ H) :
    ¬P.neg i ≤ H := by
  intro k
  have e := (P.axis i).separate p b k
  rw [inf_eq_left.mpr a] at e
  have m : (P.axis i).X 1 ∈ P.pos i := (P.axis i).X_mem 1
  rw [e,mem_bot] at m
  exact one_ne_zero ((P.axis i).inj (m.trans (P.axis i).zero.symm))

include p

theorem impossible (i : I) : ¬P.neg i ≤ D.U :=
  exclusive p (D.primary p) i (D.positive i)

theorem certified {l : List I} (h : ∀ i, P.pos i ≤ move (word P l) D.U) :
    word P l ∈ torus P := by
  refine (D.descent l).resolve_right ?_
  rintro ⟨i,k⟩
  have b : IsPGroup p (move (word P l) D.U) :=
    (D.primary p).map (MulAut.conj (word P l)).toMonoidHom
  exact exclusive p b i (h i) k

theorem neutral {l : List I} (a : word P l ∈ D.U.normalizer) : word P l ∈ torus P :=
  D.certified p (l := l) fun i => (D.positive i).trans_eq (move_iff.mpr a).symm

end Chart

end QIso.Supplement.RootSystem
