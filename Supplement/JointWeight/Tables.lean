import Supplement.JointWeight.Socle
import Supplement.JointWeight.Product

/-!
# A joint bound on the simple factors of a table action

Take the full preimage of the replacement product in one step.
The original action is only restricted to a subgroup. There is no
assumption that a product in the quotient lifts as a subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

open Coordinate
variable {G α : Type u} [Group G] [Finite G] [Fintype α] [Nonempty α] {c : ℝ}

/-- Select the product separately inside each simple factor before
taking a single full preimage. -/
def Choices (k : ℝ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    ∃ R : Replacement T, charge T ≤ k * ∑ _ : Fin R.count, lg (leastIndex R.B)

theorem of_choices {k : ℝ} (hk : 0 ≤ k) (pick : Choices.{u} k)
    (perm : PermutationBound.{u} 4) (linear : IndexBound.{u} c)
    (hc : 2 ≤ c) (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ (2*k)*c*Real.logb 2 (Fintype.card α) := by
  obtain ⟨H,_,_,π,onto,sol,h⟩ := reduced_quotient G
  choose R price using (fun i : Coordinate (socle H) => pick i.Factor i.nonab)
  let J := Replacement.Index R
  let U := Replacement.Family R
  letI : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  let f := (socle H).subtype.comp (h.product.symm.toMonoidHom.comp (Replacement.inclusion R))
  have inj : Function.Injective f := (socle H).subtype_injective.comp
    (h.product.symm.injective.comp (Replacement.injective R))
  obtain ⟨K,q,full,_⟩ := preimage_product π onto f inj
  have na (j : J) : Nonabelian (U j) := (R j.1).nonab
  have bound := product (ρ.comp K.subtype) q P (faithful.comp K.subtype_injective)
    (fun x => acts x.val) full (linear J U na) hc na
  rw [omega_extension π onto,omega_soluble π.ker,zero_add,
    show (2*k)*c*Real.logb 2 (Fintype.card α) = k*(2*c*lg (Fintype.card α)) by unfold lg; ring]
  apply (socle_charge h perm).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound hk)
  rw [Fintype.sum_sigma,mul_sum]
  exact sum_le_sum fun i _ => price i

theorem table (perm : PermutationBound.{u} 4) (linear : IndexBound.{u} c)
    (hc : 2 ≤ c) (out : OuterMass.{u}) (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 10*c*Real.logb 2 (Fintype.card α) := by
  have p : Choices.{u} 5 := fun _ _ _ _ h => block out h
  simpa only [show (2:ℝ)*5 = 10 by norm_num] using
    of_choices (by norm_num) p perm linear hc P ρ faithful acts

def constant (a : ℝ) : ℝ := 10*linearConstant a

variable {a : ℝ} (maroti : PrimitivePrice.{u}) (jp : PrimitiveLinear.{u} a)
  (out : OuterMass.{u})
include maroti jp out

theorem mass (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ constant a*Real.logb 2 (Fintype.card α) :=
  table maroti.permutation (jp.index_bound maroti).index
    (by unfold linearConstant; linarith [le_max_right a 6]) out P ρ faithful acts

theorem automorphisms (P : Table α) (J : Subgroup (Perm α)) (le : J ≤ P.aut) :
    omegaSum J ≤ constant a*Real.logb 2 (Fintype.card α) :=
  mass maroti jp out P J.subtype J.subtype_injective (fun x => le x.property)

theorem autotopisms (P : Table α) (r b s : G →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x)) :
    omegaSum G ≤ 2*constant a*Real.logb 2 (Fintype.card α) := by
  have h := mass maroti jp out P.cells (cellAction r b)
    (cell_faithful P r b s faithful acts) (fun x => P.cells_iso P (acts x))
  rw [Fintype.card_prod,← sq,Nat.cast_pow,Real.logb_pow] at h
  exact h.trans (le_of_eq (by push_cast; ring))

theorem paratopisms (P : Table α) (τ : G →* Perm (Fin 3)) (r b s : τ.ker →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x)) :
    omegaSum G ≤ 2*constant a*Real.logb 2 (Fintype.card α) := by
  rw [roles_free τ]
  exact autotopisms maroti jp out P r b s faithful acts

end QIso.Supplement.JointWeight
