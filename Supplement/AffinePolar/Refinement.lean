import Supplement.AffinePolar.Hyperplanes
import Supplement.ProjectiveGenerators

/-!
# Recovering the full isometry group

The same multiplier works on the polar and quadratic forms.
In the marked case the discrepancy is additive, even in
characteristic two, and vanishes on a spanning cone.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AffinePolar
open Module Submodule Recognition Isometry
open Polar hiding step
universe v u
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {O : Model K V} {D : Model K W} {x y z : V} {a b c : K}

variable {e : Equiv.Perm (PolarPoint O)} {A : Coordinates K V K V}
  [Finite K] [Finite V]

theorem Models.quadratic (h : Models e A) (hi : 3 ≤ finrank K V)
    (p : ∀ x y, O.B (A.e x) (A.e y) = c * A.field (O.B x y)) :
    ∀ x, O.q (A.e x) = c * A.field (O.q x) := by
  cases m : O.marked with
  | false =>
    intro x
    rw [(O.plain m).1]
    simp
  | true =>
    let δ : V →+ K := {
      toFun x := O.q (A.e x) - c * A.field (O.q x)
      map_zero' := by rw [map_zero,(origin O).2,map_zero,mul_zero,sub_self]
      map_add' x y := by
        rw [map_add,(O.extra m).2.2,(O.extra m).2.2,p,map_add,map_add,mul_add,mul_add]
        abel }
    have i (v : V) (t : Singular O v) : δ v = 0 := by
      change O.q (A.e v) - c * A.field (O.q v) = 0
      rw [(h.singular t).2,t.2,map_zero,mul_zero,sub_self]
    intro v
    apply sub_eq_zero.mp
    change δ v = 0
    obtain ⟨x,y,z,l,j,k,rfl⟩ := spans O (PolarIndex.pair O hi) v
    rw [map_sub,map_add,i x l,i y j,i z k,add_zero,sub_self]

theorem Models.full (h : Models e A) (hi : PolarRange O) :
    (fullGroup O).map A.matrices ≤ fullGroup O := by
  have := hi.dim
  obtain ⟨c,_,p⟩ := (h.rays hi hi).multiplier (.inl (by omega)) A.scale
  have q := h.quadratic (by omega) p
  rintro _ ⟨g,u,rfl⟩
  change A.move g ∈ fullGroup O
  constructor
  · intro y z
    obtain ⟨a,rfl⟩ := A.e.surjective y
    obtain ⟨b,rfl⟩ := A.e.surjective z
    rw [A.move_apply,A.move_apply,p,u.1,p]
  intro y
  obtain ⟨a,rfl⟩ := A.e.surjective y
  rw [A.move_apply,q,u.2,q]

theorem Models.derived (h : Models e A) (hi : PolarRange O)
    (a : Recognition.Derived O) : A.move a.val ∈ Recognition.Derived O := by
  have t : (Recognition.Derived O).map A.matrices ≤ Recognition.Derived O := by
    unfold Recognition.Derived
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono (h.full hi) (h.full hi)
  exact t ⟨_,a.property,rfl⟩

end QIso.Supplement.AffinePolar
