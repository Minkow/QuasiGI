import Supplement.RankTwo.Cost
import Supplement.RankTwo.Symplectic

/-!
# Restriction to the inner group in dimension four

The degree estimates apply to the faithful restriction, with no
condition on its orbits. The order estimate bounds the original
acting group, including any field or graph automorphisms.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {T : Type w} [Group T]

open Primitive Factors
variable {G : Type v} [Group G] [Finite G] [IsSimpleGroup G]

theorem Image.component {X : Type w} [Finite X] (w : Image G) (na : Diagonal.Nonabelian G)
    (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (ρ : J →* Equiv.Perm X) (i : Function.Injective ρ) (j : 2^26 < Nat.card J) :
    ComponentCost (Nat.card X) (bits J) := by
  obtain ⟨K,V,_,_,_,_,_,O,d,s,q,⟨e⟩⟩ := w
  let r := (ρ.comp (Primitive.inside h)).comp e.symm.toMonoidHom
  have m : Function.Injective r := (i.comp (inside_injective h na)).comp e.symm.injective
  have b : Nat.card J ≤ Nat.card (MulAut (Projectivization (fullGroup O))) :=
    J.card_le_card_group.trans_eq (Nat.card_congr (MulAut.congr e).toEquiv)
  rcases s with t|f
  · exact unitary d q t r m b j
  exact symplectic d (Or.inr f) q (fun x => O.vanishes (f x)) r m b j

end QIso.Supplement.RankTwo
