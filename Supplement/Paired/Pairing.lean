import Supplement.Paired.Coefficients

/-!
# Surjectivity of each nonzero row

A single nonzero coefficient makes the corresponding variable run
through the entire central line in the commutator. No formula for
the radical or the order of the generated subgroup is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Subgroup Multiplicative
universe v u
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Directions
variable (P : Directions I F G)

def embed : Multiplicative F →* P.group :=
  P.line.codRestrict P.group (fun a => P.z_mem a.toAdd)

abbrev axis := P.embed.range

theorem axis_card : Nat.card P.axis = Nat.card F := by
  have j : Function.Injective P.embed := fun _ _ e => P.inj (congrArg Subtype.val e)
  exact (Nat.card_congr (P.embed.ofInjective j).toEquiv).symm.trans
    (Nat.card_congr toAdd)

theorem inside {g h : G} (m : g ∈ P.group) (n : h ∈ P.group) :
    ∃ d : F, ⁅g,h⁆ = P.z d := by
  induction n using closure_induction with
  | mem h k =>
    rcases k with ⟨a,rfl⟩ | ⟨i,t,rfl⟩
    · exact ⟨0,(P.commutes m a).commutator_eq.trans P.zero.symm⟩
    obtain ⟨a,p⟩ := P.reads m
    refine ⟨-(t*a i),?_⟩
    rw [←commutatorElement_inv,P.neg,p i t]
  | one => exact ⟨0,(commutatorElement_one_right g).trans P.zero.symm⟩
  | mul _ _ l _ u v =>
    obtain ⟨_,a⟩ := u
    obtain ⟨_,b⟩ := v
    exact ⟨_,P.mul_right l a b⟩
  | inv _ l u =>
    obtain ⟨_,a⟩ := u
    exact ⟨_,P.inv_right l a⟩

theorem pairing : Unital.Pairing P.axis P.record.ker := by
  constructor
  · rintro _ ⟨a,rfl⟩
    exact mem_center_iff.mpr fun g => Subtype.ext (P.commutes g.property a.toAdd).eq
  · intro g h
    obtain ⟨c,e⟩ := P.inside g.property h.property
    exact ⟨ofAdd c,Subtype.ext e.symm⟩
  rintro g n _ ⟨a,rfl⟩
  have t : ∃ i, P.coeff g i ≠ 0 := by
    by_contra! l
    exact n (MonoidHom.mem_ker.mpr (congrArg ofAdd (show P.coeff g = 0 from funext l)))
  obtain ⟨i,k⟩ := t
  let s := a.toAdd / P.coeff g i
  refine ⟨⟨P.x i s,P.x_mem _ _⟩,Subtype.ext ?_⟩
  change ⁅P.x i s,g.val⁆ = P.z a.toAdd
  rw [P.spec g i s,div_mul_cancel₀ _ k]

end Directions

end QIso.Supplement.Fusion
