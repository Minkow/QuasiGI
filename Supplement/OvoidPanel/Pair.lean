import Supplement.OvoidPanel.Ends

/-!
# Two generators for a group with the two pinned ends

No assumption on the order of the group, on a Sylow subgroup,
or on the interior commutators is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Twist F}

namespace Link
variable (P : Link S G)

theorem generators [Finite F] (e : P.Ends) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨a,h⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨c,rfl⟩ := Suzuki.square_surjective S a
  obtain ⟨b,rfl⟩ := Suzuki.square_surjective S c
  rw [←pow_mul] at h
  let H := closure {P.first b,P.second}
  have m : P.first b ∈ H := subset_closure (Set.mem_insert _ _)
  have k : P.second ∈ H := subset_closure (Or.inr rfl)
  obtain ⟨l,r,w⟩ := P.recover_roots h m k
  exact ⟨_,_,P.both_sides e l r w⟩

end Link

def Pinned (G : Type v) [Group G] : Prop :=
  ∃ (F : Type v) (_ : Field F) (_ : CharP F 2) (_ : Finite F)
    (S : Twist F) (P : Link S G), P.Ends

theorem Pinned.pair (h : Pinned G) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨K,_,_,_,R,P,e⟩ := h
  exact P.generators e

end QIso.Supplement.Octagon
