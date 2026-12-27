import Supplement.SimpleOrders.Bound
import Supplement.SmallBase
import Supplement.CentralLift

/-!
# Matrix presentations of a classical socle

A central image of the derived group suffices. In particular one can
use the usual projective map, with scalar kernel. In odd orthogonal
dimension in characteristic two we pass through the isomorphism of
the full groups before taking the derived group and its center.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Subgroup Diagonal
universe u

variable {K V T : Type u} [Field K] [Finite K] [AddCommGroup V]
  [Module K V] [Finite V] [Group T] {J : Subgroup (V ≃ₗ[K] V)}

/-- The two derived groups are subgroups of different linear groups. -/
def odd_derived (O : OddForm K V) :
    Derived (quadraticGroup K O.q) ≃* Derived O.alternating.iso :=
  let H := quadraticGroup K O.q
  let R := _root_.commutator H
  let f := R.equivMapOfInjective H.subtype H.subtype_injective
  let g := R.equivMapOfInjective (O.alternating.iso.subtype.comp O.project)
    (O.alternating.iso.subtype_injective.comp O.faithful)
  (f.trans (MulEquiv.subgroupCongr (map_subtype_commutator H))).symm.trans
    (g.trans (MulEquiv.subgroupCongr O.image_derived))

theorem matrix (h : MatrixModel J) (e : T ≃* Projectivization J) :
    ClassicalFrom 0 T := by
  rcases h with j|⟨O,rfl⟩
  · exact ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      J,j,Nat.zero_le _,⟨e⟩⟩
  letI : Finite O.space := Finite.of_surjective O.π O.rad.mkQ_surjective
  exact ⟨K,O.space,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    O.alternating.iso,.symplectic O.alternating (fun _ => rfl) (fun x => O.alt (O.pick x)),
    Nat.zero_le _,⟨e.trans (centralQuotient (odd_derived O))⟩⟩

/-- A presentation by an epimorphism, without choosing a quotient
identification or specifying its exact kernel. -/
def MatrixSource (T : Type u) [Group T] : Prop :=
  ∃ (F W : Type u) (_ : Field F) (_ : Finite F) (_ : AddCommGroup W)
    (_ : Module F W) (_ : Finite W) (H : Subgroup (W ≃ₗ[F] W)),
    MatrixModel H ∧ ∃ π : Derived H →* T, Function.Surjective π ∧ π.ker ≤ center (Derived H)

variable [IsSimpleGroup T]

theorem matrix_iff (na : Nonabelian T) : MatrixSource T ↔ ClassicalFrom 0 T := by
  constructor
  · rintro ⟨F,W,_,_,_,_,_,H,h,π,s,k⟩
    exact matrix h ((QuotientGroup.quotientKerEquivOfSurjective π s).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (central_kernel na π s k)))
  rintro ⟨F,W,_,_,_,_,_,H,h,_,⟨e⟩⟩
  let q := QuotientGroup.mk' (center (Derived H))
  refine ⟨F,W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,H,
    Or.inl h,e.symm.toMonoidHom.comp q,e.symm.surjective.comp
      (QuotientGroup.mk'_surjective _),?_⟩
  intro g a
  have t : e.symm (q g) = 1 := MonoidHom.mem_ker.mp a
  exact (QuotientGroup.eq_one_iff g).mp (e.symm.injective (t.trans (map_one e.symm).symm))

omit [IsSimpleGroup T] in
theorem of_scalars (m : MatrixModel J) (π : Derived J →* T) (s : Function.Surjective π)
    (scalar : ∀ g : Derived J, π g = 1 → ∃ a : K, ∀ x, g.val x = a • x) :
    MatrixSource T := by
  refine ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,J,
    m,π,s,?_⟩
  intro g k
  obtain ⟨a,w⟩ := scalar g (MonoidHom.mem_ker.mp k)
  apply mem_center_iff.mpr
  intro x
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change x.val (g.val v) = g.val (x.val v)
  rw [w,w,map_smul]

end QIso.Supplement.SimpleOrders
