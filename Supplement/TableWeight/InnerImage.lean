import Supplement.TableWeight.Weight
import Supplement.Primitive.Inner

/-!
# The outer part of a conjugation image

This is the same extension in the two actions used below.
The outer image need only be a subgroup of the outer group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Overlap Diagonal Subgroup Primitive
universe u
variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

theorem inner_image (w : Weight.{u}) (na : Nonabelian T)
    (J : Subgroup (MulAut T)) (h : ContainsInner J) :
    ∃ A : Subgroup (Out T), w.total J = w.total T + w.total A := by
  let f := (QuotientGroup.mk' (inners T)).comp J.subtype
  have ker : (inside h).range = f.ker := by
    ext g
    change _ ↔ g.val ∈ (QuotientGroup.mk' (inners T)).ker
    rw [QuotientGroup.ker_mk']
    exact ⟨fun ⟨a,ha⟩ => ⟨a,congrArg Subtype.val ha⟩,
      fun ⟨a,ha⟩ => ⟨a,Subtype.ext ha⟩⟩
  let e : T ≃* (inside h).range := MonoidHom.ofInjective (inside_injective h na)
  exact ⟨f.range, by rw [w.image f,←ker,←w.congr e]⟩

end QIso.Supplement.TableWeight
