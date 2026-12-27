import Supplement.BinaryStrings.Exchange

/-!
# A bijective coordinate for the upper short group

Identify the intermediate component with the action of
the long turn. This gives surjectivity without dividing
a commutator constant by two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]

omit [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G] in
theorem initial : ∃ a : Fˣ, (P.axis B).X (a:F) = r.d 1 := by
  have t : r.d 1 ∈ (P.axis B).pos := (T.pos B).le (r.d_mem 1)
  obtain ⟨u,e⟩ := t
  have n : u ≠ 0 := by
    intro k
    rw [k,Axis.zero,d] at e
    exact r.transitive.nonzero ((MulAut.conj (direction P).s⁻¹).injective
      (e.symm.trans (map_one _).symm))
  exact ⟨Units.mk0 u n,e⟩

include s

theorem interchange {a : Fˣ} (h : (P.axis B).X (a:F) = r.d 1) (x : F) :
    MulAut.conj (Pin.turn (P.axis B) a) ((direction P).X x) = r.companion x := by
  have t := T.direction_pos.le ((direction P).X_mem x)
  have j : MulAut.conj (Pin.turn (P.axis B) a) ((direction P).X x) ∈ T.U V.shortPlus :=
    (T.move_up s.weights a).le (move_intro _ t)
  have m := r.companion_mem s x
  have z := r.mem (x^2)
  have l := (P.axis B).Y_mem (-(↑(a⁻¹) : F))
  have k := (T.axes_silent (i := B) rfl).2
  have f : ⁅(P.axis B).X (a:F),(direction P).X x⁆ = r.companion x * r.line (ofAdd (x^2)) :=
    h.symm ▸ r.product_reverse s x
  rw [Pin.word] at j ⊢
  exact middle_value (T.short_cut s.weights 2) (mem_sup_left t) m (mem_sup_right z)
    (StringLaw.quiet (T.start_commute s.weights 2) l t) (StringLaw.quiet k z l).symm
    (r.companion_commute s x x).symm (StringLaw.quiet (T.central V.plus_layer.pos) z m).symm
    (T.negative_terms s.weights 2 (commutator_mem_commutator l m)) f j
    (fun _ u => StringLaw.quiet (T.end_commute s.weights 2) ((P.axis B).X_mem (a:F)) u)

include r in
theorem covers {g : G} (m : g ∈ T.U V.shortPlus) : ∃ t, r.companion t = g := by
  obtain ⟨a,h⟩ := r.initial
  rw [←T.move_up s.weights a,←T.direction_pos] at m
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := m
  exact ⟨t,(r.interchange s h t).symm⟩

end Data.Family

end QIso.Supplement.TwoLengths
