import Supplement.TableWeight.Product
import Supplement.TableWeight.Socle

/-!
# Automorphisms of a complete table

This formulation separates the permutation, linear and outer estimates. It
allows subgroups and repeated simple factors and restricts the given
action to a full preimage. Permuting the three roles has zero
nonabelian cost.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive Coordinate
universe u
variable {k : ℝ}
variable {G α : Type u} [Group G] [Finite G] [Fintype α] [Nonempty α]
    (perm : Priced omegaWeight.{u}) (order : Priced weight.{u}) (jp : LinearPrice weight.{u} k) (out : JointWeight.OuterMass.{u})
include perm order jp out

theorem mass (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ (8/3*k) * Real.logb 2 (Fintype.card α) := by
  obtain ⟨H,_,_,π,onto,sol,h⟩ := reduced_quotient G
  choose R price using (fun i : Coordinate (socle H) => pick out i.nonab)
  let J := Pieces.Index R
  let U := Pieces.Family R
  letI : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  let f := (socle H).subtype.comp (h.product.symm.toMonoidHom.comp (Pieces.inclusion R))
  have inj : Function.Injective f := (socle H).subtype_injective.comp
    (h.product.symm.injective.comp (Pieces.injective R))
  obtain ⟨K,q,full,_⟩ := preimage_product π onto f inj
  have na (j : J) : Nonabelian (U j) := ((R j.1).item j.2).nonab
  have bound := product (ρ.comp K.subtype) q order jp P
    (faithful.comp K.subtype_injective) (fun x => acts x.val) full na
  rw [omega_extension π onto,omega_soluble π.ker,zero_add,
    show (8/3*k) * Real.logb 2 (Fintype.card α) = 2*((4/3*k) * lg (Fintype.card α)) by unfold lg; ring]
  apply (socle_price h (permutation perm)).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by norm_num))
  rw [Fintype.sum_sigma,mul_sum]
  exact sum_le_sum fun i _ => price i

theorem automorphisms (P : Table α) (J : Subgroup (Perm α)) (le : J ≤ P.aut) :
    omegaSum J ≤ (8/3*k) * Real.logb 2 (Fintype.card α) :=
  mass perm order jp out P J.subtype J.subtype_injective (fun x => le x.property)

theorem autotopisms (P : Table α) (r b s : G →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x)) :
    omegaSum G ≤ (16/3*k) * Real.logb 2 (Fintype.card α) := by
  have h := mass perm order jp out P.cells (cellAction r b)
    (cell_faithful P r b s faithful acts) (fun x => P.cells_iso P (acts x))
  rw [Fintype.card_prod,← sq,Nat.cast_pow,Real.logb_pow] at h
  exact h.trans (le_of_eq (by push_cast; ring))

theorem paratopisms (P : Table α) (τ : G →* Perm (Fin 3)) (r b s : τ.ker →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x)) :
    omegaSum G ≤ (16/3*k) * Real.logb 2 (Fintype.card α) := by
  rw [roles_free τ]
  exact autotopisms perm order jp out P r b s faithful acts

end QIso.Supplement.TableWeight
