import Supplement.Faces.Count
import Supplement.Realization.Conclusion
import Supplement.Outer.Duality

/-!
# The subgroup of semilinear automorphisms has index at most three

Two twists of the point action are equivalent only if their
relative automorphism is semilinear. The subgroup need not be
normal.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Faces
open Module Submodule Polar Isometry Recognition
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W L : Submodule K V} {x y z r : V}

open Outer
abbrev Aut (O : Model K V) := MulAut (Projectivization (fullGroup O))
variable [Finite V] [Finite K]

def semi (O : Model K V) : Subgroup (Aut O) := by
  letI := Implementer.finiteLinear K V
  let T := Recognition.Derived O
  have c := direct_closed T.subtype
  exact { carrier := {a | Direct T.subtype a}
          one_mem' := c.one
          mul_mem' := c.mul
          inv_mem' := c.inv }

variable (hi : PolarRange O)

abbrev twist (O : Model K V) (hi : PolarRange O) (a : Aut O) :=
  centralCover (Isometry.separated_range O hi) a

include hi

theorem relative (a b : Aut O) (e : Equiv.Perm (PolarPoint O))
    (m : Matches (polarAction (twist O hi a)) (polarAction (twist O hi b)) e) :
    b⁻¹*a ∈ semi O := by
  let D := twist O hi (b⁻¹*a)
  let E := twist O hi 1
  let A := twist O hi a
  let B := twist O hi b
  have u : Matches (polarAction D) (polarAction E) e := by
    intro t X
    obtain ⟨g,rfl⟩ := D.onto t
    obtain ⟨f,h⟩ := E.onto (D.π g)
    have k : B.π f = A.π g := by
      change QuotientGroup.mk f = b⁻¹ (a (QuotientGroup.mk g)) at h
      change b (QuotientGroup.mk f) = a (QuotientGroup.mk g)
      rw [h,MulAut.apply_inv_self]
    have l := m (A.π g) X
    unfold polarAction at l ⊢
    rw [A.act_eq,←k,B.act_eq] at l
    rw [D.act_eq,←h,E.act_eq]
    exact l
  obtain ⟨_,r,h⟩ := Realization.polar_induces O hi (b⁻¹*a) e u
  exact r.carries hi h

theorem index_range : (semi O).index ≤ if finrank K V = 4 then 2 else 3 := by
  letI := Implementer.finiteLinear K V
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  choose f h using (QuotientGroup.mk_surjective (s := semi O))
  rw [Subgroup.index_eq_card]
  apply count hi (twist O hi 1) (fun i => twist O hi (f i)) p
  rintro i j ⟨e,m⟩
  exact (h i).symm.trans ((QuotientGroup.eq.mpr (relative hi _ _ e m)).symm.trans (h j))

omit hi in
theorem index (d : 5 ≤ finrank K V) (O : Model K V) : (semi O).index ≤ 3 := by
  simpa only [if_neg (by omega : finrank K V ≠ 4)] using index_range (O := O) (.inl d)

end QIso.Supplement.Faces
