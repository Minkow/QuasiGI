import Supplement.SmallWitt.Images

/-!
# Automorphisms fixing a point stabilizer

On a transitive set, fixing a point stabilizer permits the
reconstruction of the induced permutation that fixes that point.
There is no assumed action of all automorphisms on the letters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]
variable {A : Type w} [Group A] [IsPretransitive G X]

namespace Origin

variable (z : X) (φ : A →* MulAut G)

def place (a : A) (x : X) : X := φ a (exists_smul_eq G z x).choose • z

variable (h : ∀ a : A, φ a • stabilizer G z = stabilizer G z)
include h

theorem point (a : A) (g : G) : place z φ a (g • z) = φ a g • z := by
  let u := (exists_smul_eq G z (g • z)).choose
  have e : u • z = g • z := (exists_smul_eq G z (g • z)).choose_spec
  have m : g⁻¹*u ∈ stabilizer G z := mem_stabilizer_iff.mpr
    (by rw [mul_smul,e,inv_smul_smul])
  have q := (aut_mem (a := φ a)).mpr m
  rw [h,map_mul,map_inv,mem_stabilizer_iff,mul_smul,inv_smul_eq_iff] at q
  exact q

theorem identity (x : X) : place z φ 1 x = x := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G z x
  rw [point z φ h,map_one]
  rfl

theorem compose (a b : A) (x : X) :
    place z φ (a*b) x = place z φ a (place z φ b x) := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G z x
  rw [point z φ h,point z φ h,point z φ h,map_mul]
  rfl

def letters : A →* Perm X where
  toFun a := {
    toFun := place z φ a
    invFun := place z φ a⁻¹
    left_inv := fun x => by rw [←compose z φ h,inv_mul_cancel,identity z φ h]
    right_inv := fun x => by rw [←compose z φ h,mul_inv_cancel,identity z φ h] }
  map_one' := Equiv.ext (identity z φ h)
  map_mul' a b := Equiv.ext (compose z φ h a b)

theorem intertwine (a : A) (g : G) (x : X) :
    letters z φ h a (g • x) = φ a g • letters z φ h a x := by
  obtain ⟨k,rfl⟩ := exists_smul_eq G z x
  change place z φ a _ = _ • place z φ a _
  rw [←mul_smul,point z φ h,point z φ h,map_mul,mul_smul]

theorem injective [FaithfulSMul G X] (i : Function.Injective φ) :
    Function.Injective (letters z φ h) := by
  intro a b e
  apply i
  apply MulEquiv.ext
  intro g
  apply eq_of_smul_eq_smul (α := X)
  intro x
  obtain ⟨y,rfl⟩ := (letters z φ h b).surjective x
  rw [←intertwine,←e,intertwine]

end Origin

end

/-!
## Bounding the automorphisms that also fix the point stabilizer

The induced permutations normalize the cyclic subgroup of order
eleven on twelve letters. No extension of this action to all
automorphisms is required.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]
variable {A : Type w} [Group A]

theorem Origin.normalizes [IsPretransitive G X] [Finite X] [FaithfulSMul G X]
    (z : X) (φ : A →* MulAut G) (i : Function.Injective φ)
    (h : ∀ a : A, φ a • stabilizer G z = stabilizer G z)
    {P : Subgroup G} (q : ∀ a : A, φ a • P = P)
    (s : Nat.card X ≤ 12) (m : Nat.card P = 11) :
    Nat.card A ∣ 110 := by
  let ρ := letters z φ h
  have j : ρ.range ≤ (P.map (toPermHom G X)).normalizer := by
    rintro _ ⟨a,rfl⟩
    apply mem_normalizer_fintype
    rintro _ ⟨g,v,rfl⟩
    refine ⟨φ a g,by rw [←q a]; exact aut_mem.mpr v,?_⟩
    apply Equiv.ext
    intro y
    obtain ⟨x,rfl⟩ := (ρ a).surjective y
    rw [Perm.mul_apply,Perm.inv_apply_self,Perm.mul_apply]
    exact (intertwine z φ h a g x).symm
  have l := card_dvd_of_le j
  rw [←Nat.card_congr (ρ.ofInjective (injective z φ h i)).toEquiv] at l
  exact l.trans (normalizer_eleven s ((card_map_of_injective (faithful_action G X)).trans m))

namespace Twelve
variable (D : Twelve G X) [Finite X] [Finite G] [FaithfulSMul G X]
include D
theorem normalizer (P : Sylow 11 G) :
    Nat.card (stabilizer (MulAut G) P) ∣ 220 := by
  obtain ⟨z,n⟩ := D.fixed P
  let U := stabilizer (MulAut G) P
  let H := stabilizer G z
  let J := stabilizer U H
  letI := D.transitive
  let φ := U.subtype.comp J.subtype
  have c : Nat.card J ∣ 110 := Origin.normalizes z φ
    (U.subtype_injective.comp J.subtype_injective)
    (fun a => mem_stabilizer_iff.mp a.property)
    (fun a => congrArg Sylow.toSubgroup (mem_stabilizer_iff.mp a.val.property))
    D.size.le (D.c11 P)
  have l := D.two n
  have p : 0 < Nat.card (orbit U H) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨H,mem_orbit_self H⟩⟩,inferInstance⟩
  have b : Nat.card (orbit U H) ∣ 2 := by
    change Nat.card (orbit U H) ≤ 2 at l
    rcases (by omega : Nat.card (orbit U H) = 1 ∨ Nat.card (orbit U H) = 2) with e|e
    · rw [e]; exact one_dvd _
    rw [e]
  rw [←orbit_order U H]
  exact mul_dvd_mul b c

end Twelve

end

end QIso.Supplement.Witt
