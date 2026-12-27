import Supplement.TwoLengths.Turns

/-!
# Projecting a commutator to one face

Factor off the only root in the face. After a change of
chamber it is negative and every other factor stays positive.
Disjointness forces the entire complementary product to be
the identity. No uniqueness of a collected expression is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P)

theorem strip {H M X U V : Subgroup G} {g : G} (a : H ≤ M ⊔ X) (n : M ≤ X.normalizer)
    (u : move g X ≤ U) (v : move g M ≤ V) (w : move g H ≤ V) (b : U ⊓ V = ⊥) :
    H ≤ M := by
  intro z h
  have k : MulAut.conj g z ∈ V := w (move_intro _ h)
  obtain ⟨x,m,y,t,rfl⟩ := sup_factors n (a h)
  rw [map_mul] at k
  have l : MulAut.conj g y ∈ U ⊓ V :=
    ⟨u (move_intro _ t),(V.mul_mem_cancel_left (show MulAut.conj g x ∈ V from
      v (move_intro _ m))).mp k⟩
  rw [b,mem_bot] at l
  have e : y = 1 := (MulAut.conj g).injective (l.trans (map_one _).symm)
  rwa [e,mul_one]

variable (h : Multipliers P)

abbrev opposite (T : Data P) (h : Multipliers P) :=
  move ((axes P).n^6) (T.chart h).U

theorem negative (x : Positive) : T.U (-x.val) ≤ T.opposite h :=
  (T.action_six x.property.1).ge.trans (move_le _ ((T.chart h).root x))

theorem neg_le (i : Node) : P.neg i ≤ T.opposite h :=
  (T.neg i).ge.trans (T.negative h (Positive.simple i))

theorem disjoint [Finite G] [Finite F] [Finite K] [IsSimpleGroup G]
    (p : ℕ) [CharP F p] [CharP K p] :
    (T.chart h).U ⊓ T.opposite h = ⊥ := by
  obtain ⟨l,e⟩ := lift P 6
  have r : RootSystem.Reverses P l 1 := fun i => e.symm ▸ T.simple_reversal i
  unfold opposite
  rw [←e]
  exact (T.chart h).disjoint p r A

theorem high (i j : Node) : ⁅P.pos i,P.pos j⁆ ≤ (T.chart h).block Positive.high := by
  rw [←T.pos,←T.pos]
  apply (T.upper (Positive.simple i) (Positive.simple j)).trans
  apply iSup₂_le
  intro y k
  have a := k.1
  rw [Positive.unit] at a
  exact (T.chart h).in_block (Positive.mem.mpr a)

theorem after : (T.chart h).Upper Positive.high := by
  intro x m y k
  exact Positive.mem.mpr ((Positive.mem.mp m).trans k)

theorem moved_high {i j u v : Node} {g : G} (a : move g (P.pos i) = P.neg u)
    (b : move g (P.pos j) = P.neg v) : move g ⁅P.pos i,P.pos j⁆ ≤ T.opposite h := by
  rw [StringLaw.conjugate,a,b]
  apply commutator_le.mpr
  intro x m y n
  have s := T.neg_le h u m
  have t := T.neg_le h v n
  exact mul_mem (mul_mem (mul_mem s t) (inv_mem s)) (inv_mem t)

end Data

end QIso.Supplement.TwoLengths
