import Supplement.Paired.Columns
import Supplement.Amplification.Weight

/-!
# Producing a weight from explicit commutator columns

Only the given generator subgroups have to centralize the extra
coordinates. The common line supplies the overlap automatically.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Subgroup Index MulAction Shears
universe u v w t s
variable {G : Type v} [Group G] {C R : Subgroup G} {X : Type w}
  {Z : Type t} [CommGroup Z]

namespace Fusion.Directions
open Amplification Multiplicative

variable {F : Type v} [Field F] {I : Type u} {A : Type t} [CommGroup A]
    (P : Directions I F G) {ι : A →* G} {j : Multiplicative F →* A}

theorem weight [Finite G] [Finite F] [Finite I] (h : P.Independent)
    {m : ℕ} (n : 2*m ≤ Nat.card I) (e : ∀ a, ι (j a) = P.line a)
    (c : ∀ i t b, Commute (P.x i t) (ι b)) : Weight ι j (Nat.card F ^ m) := by
  refine ⟨P.group,inferInstance,inferInstance,P.group.subtype,P.axis,P.record.ker,
    P.pairing,?_,?_,fun a => ⟨⟨P.embed a,a,rfl⟩,e a⟩⟩
  · exact P.enough h n
  rintro ⟨g,m⟩ b
  change Commute g (ι b)
  induction m using closure_induction with
  | mem x k =>
    rcases k with ⟨a,rfl⟩ | ⟨i,t,rfl⟩
    · rw [z,←e]
      exact (Commute.all _ _).map ι
    exact c i t b
  | one => exact Commute.one_left _
  | mul _ _ _ _ a b => exact a.mul_left b
  | inv _ _ a => exact a.inv_left

end Fusion.Directions

end QIso.Supplement
