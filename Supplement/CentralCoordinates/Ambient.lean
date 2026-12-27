import Supplement.CentralCoordinates.Block

/-!
# Pulling actions back from the ambient group

A conjugator need only send the generators into the generated
subgroup. All equations can be verified in the ambient group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.CentralCoordinates
open Subgroup Multiplicative QuadraticLabels
universe u v w
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Block
variable {B : Block G}

abbrev Line (B : Block G) (F : Type v) [Field F] :=
  {l : Multiplicative F →* G // ∀ x, l x ∈ B.group}

def atPoint (l : B.Line F) (x : F) := l.val (ofAdd x)

def coord (l : B.Line F) : F →+ B.Space :=
  MonoidHom.toAdditiveRight (l.val.codRestrict B.group l.property)

theorem point_coord (l : B.Line F) (x : F) :
    B.point (coord l x) = atPoint l x := rfl

def Preserves (B : Block G) (g : G) :=
  ∀ x ∈ B.generators, MulAut.conj g x ∈ B.group

variable {g : G}

theorem Preserves.closed (h : B.Preserves g) {x : G} (m : x ∈ B.group) :
    MulAut.conj g x ∈ B.group := by
  have e : B.group ≤ B.group.comap (MulAut.conj g).toMonoidHom :=
    (closure_le _).mpr (fun _ hx => h _ hx)
  exact e m

def linear (h : B.Preserves g) : B.Space →+ B.Space :=
  MonoidHom.toAdditive (((MulAut.conj g).toMonoidHom.comp B.group.subtype).codRestrict
    B.group (fun x => h.closed x.property))

theorem point_linear (h : B.Preserves g) (b : B.Space) :
    B.point (linear h b) = MulAut.conj g (B.point b) := rfl

theorem acts (h : B.Preserves g) : Acts B.includeMap (linear h) :=
  ⟨g,fun _ => rfl⟩

theorem fix (h : B.Preserves g) {l : B.Line F}
    (e : ∀ x, MulAut.conj g (atPoint l x) = atPoint l x) :
    ∀ x, linear h (coord l x) = coord l x :=
  fun x => B.faithful (e x)

theorem maps (h : B.Preserves g) {l k : B.Line F}
    (e : ∀ x, MulAut.conj g (atPoint l x) = atPoint k x) :
    ∀ x, linear h (coord l x) = coord k x :=
  fun x => B.faithful (e x)

theorem generators_commute {x : G} (h : ∀ z ∈ B.generators, Commute x z)
    (b : Multiplicative B.Space) : Commute x (B.includeMap b) := by
  have q : B.includeMap b ∈ B.group := (b : B.group).property
  generalize B.includeMap b = y at *
  induction q using closure_induction with
  | mem z m => exact h z m
  | one => exact Commute.one_right _
  | mul _ _ _ _ a c => exact a.mul_right c
  | inv _ _ a => exact a.inv_right

end Block

end QIso.Supplement.CentralCoordinates
