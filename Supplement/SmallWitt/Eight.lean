import Supplement.SmallWitt.Parity

/-!
# A regular action on the eight remaining letters

Fix three letters pointwise. Evaluation at any other letter
is injective. For a lift interchanging the first two letters
and fixing a fourth, a commuting element in the pointwise
stabilizer must send that fourth letter to a fixed point.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D

theorem faithful_at {U : Set X} (t : U.ncard = 3) {w : X} (m : w ∉ U) :
    Function.Injective (fun g : fixingSubgroup G U => g.val • w) := by
  intro g h e
  change g.val • w = h.val • w at e
  have b : g.val⁻¹*h.val ∈ fixingSubgroup G (insert w U) := by
    rw [mem_fixingSubgroup_iff]
    rintro x (rfl|p)
    · rw [mul_smul,←e,inv_smul_smul]
    rw [mul_smul,(mem_fixingSubgroup_iff G).mp h.property x p,inv_smul_eq_iff,
      (mem_fixingSubgroup_iff G).mp g.property x p]
  rw [D.sharp (by rw [Set.ncard_insert_of_notMem m,t])] at b
  exact Subtype.ext (inv_mul_eq_one.mp (mem_bot.mp b))

theorem transposition {x y z w : X} (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    ∃ a : G, a • x = y ∧ a • y = x ∧ a • z = z ∧ a • w = w := by
  let U := ({z,w} : Set X)
  letI := D.four
  have h := SubMulAction.ofFixingSubgroup.isMultiplyPretransitive G (n := 4) (m := 2)
    U (by rw [show U.ncard = 2 from Set.ncard_pair zw])
  let i : SubMulAction.ofFixingSubgroup G U := ⟨x,not_or.mpr ⟨xz,xw⟩⟩
  let j : SubMulAction.ofFixingSubgroup G U := ⟨y,not_or.mpr ⟨yz,yw⟩⟩
  have n : i ≠ j := fun e => xy (congrArg Subtype.val e)
  obtain ⟨a,b,c⟩ := is_two_pretransitive_iff.mp h n n.symm
  have e := (mem_fixingSubgroup_iff G).mp a.property
  exact ⟨a.val,congrArg Subtype.val b,congrArg Subtype.val c,
    e z (by simp [U]),e w (by simp [U])⟩

theorem few_involutions {U : Set X} (t : U.ncard = 3) {z w : X}
    (v : z ∈ U) (m : w ∉ U) {a : G} (n : a ≠ 1) (p : a • z = z)
    (r : a • w = w) (j : ∀ g : fixingSubgroup G U, (a*g.val)^2 = 1) :
    Nat.card {g : fixingSubgroup G U // g^2 = 1} ≤ 2 := by
  let F := Function.fixedPoints (toPermHom G X a)
  let i (g : {g : fixingSubgroup G U // g^2 = 1}) : ↥(F \ {z}) := by
    refine ⟨g.val.val • w,?_,?_⟩
    · have l := coset_inverts j g.val
      rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at l
      have b : g.val.val⁻¹ = g.val.val := inv_eq_of_mul_eq_one_right
        (congrArg Subtype.val ((pow_two g.val).symm.trans g.property))
      change a • (g.val.val • w) = _
      rw [smul_smul,l,b,mul_smul,r]
    intro e
    have u : g.val.val • w = g.val.val • z := (show g.val.val • w = z from e).trans
      ((mem_fixingSubgroup_iff G).mp g.val.property z v).symm
    exact m (((MulAction.injective g.val.val) u).symm ▸ v)
  have k : Function.Injective i := fun _ _ e =>
    Subtype.ext (D.faithful_at t m (congrArg Subtype.val e))
  refine (Nat.card_le_card_of_injective i k).trans ?_
  have u : F.ncard ≤ 3 := by rw [←Nat.card_coe_set_eq]; exact D.few n
  rw [Nat.card_coe_set_eq,Set.ncard_diff (Set.singleton_subset_iff.mpr
    (show z ∈ F from p)),Set.ncard_singleton]
  omega

end Eleven

end

/-!
## Existence of an element of order eight

Without one, each lift of a transposition on a triple has
order two. Inversion forces the pointwise stabilizer to be
abelian of exponent at most four. Its subgroup killed by two
has order at most two, contradicting the stabilizer order.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D
variable [Finite G]

theorem eight (v : Signed G X) : ∃ a : G, orderOf a = 8 := by
  by_contra u
  obtain ⟨U,_,c⟩ := Set.exists_subset_card_eq (s := Set.univ (α := X))
    (by rw [Set.ncard_univ,D.size]; decide : 4 ≤ _)
  obtain ⟨x,y,z,w,xy,xz,xw,yz,yw,zw,_⟩ := Set.ncard_eq_four.mp c
  obtain ⟨a,f,g,p,r⟩ := D.transposition xy xz xw yz yw zw
  have n : a ≠ 1 := fun b => xy (by rw [b,one_smul] at f; exact f)
  let S := ({x,y,z} : Set X)
  have t : S.ncard = 3 := Set.ncard_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
  have m : w ∉ S := not_or.mpr ⟨xw.symm,not_or.mpr ⟨yw.symm,zw.symm⟩⟩
  let H := fixingSubgroup G S
  have l : Nat.card H = 8 := D.triple t
  have e (b : H) : b^8 = 1 := by rw [←l,pow_card_eq_one']
  have j (b : H) : (a*b.val)^2 = 1 := by
    have s := (mem_fixingSubgroup_iff G).mp b.property
    have i : (a*b.val) • x = y := by rw [mul_smul,s _ (by simp [S]),f]
    have k : (a*b.val) • y = x := by rw [mul_smul,s _ (by simp [S]),g]
    have o : (a*b.val) • z = z := by rw [mul_smul,s _ (by simp [S]),p]
    have h : (a*b.val)^2 ∈ H := by
      rw [mem_fixingSubgroup_iff]
      rintro q (rfl|rfl|rfl)
      · rw [pow_two,mul_smul,i,k]
      · rw [pow_two,mul_smul,k,i]
      rw [pow_two,mul_smul,o,o]
    apply D.flip_squared v xy xz yz i k o
    apply fourth_power u
    rw [show 16 = 2*8 by decide,pow_mul]
    exact congrArg Subtype.val (e ⟨_,h⟩)
  have b := D.few_involutions t (show z ∈ S by simp [S]) m n p r j
  have h : Nat.card H ≤ 4 := square_bound j (fun g => Subtype.ext (fourth_power u (by
    rw [show 16 = 8*2 by decide,pow_mul,show g.val^8 = 1 from congrArg Subtype.val (e g),one_pow]))) b
  omega

end Eleven

end

end QIso.Supplement.Witt
