import Supplement.WittLetters.Outer

/-!
# A cycle of length twenty-three in degree at most twenty-four

The subgroup has a single nontrivial orbit. No involution
centralizes a nonidentity element of this subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {H : Subgroup G}
variable [Finite X] [FaithfulSMul G X] [Finite G]
variable (s : Nat.card X ≤ 24) (c : Nat.card H = 23)
include s c

theorem remaining : Nat.card (Fix H X) + 23 = Nat.card X := by
  obtain ⟨k,p,h,_⟩ := divisor X c
  omega

omit [Finite G] in
theorem no_commuting {a g : G} (p : orderOf a = 2)
    (u : g ∈ H) (t : Commute a g) : g = 1 := by
  by_contra e
  have h := H.orderOf_dvd_natCard u
  rw [c] at h
  letI := Fintype.ofFinite X
  let f := toPermHom G X
  have b := faithful_action G X
  have v : orderOf (f g) = 23 := (orderOf_injective _ b g).trans
    (((by decide : Nat.Prime 23).eq_one_or_self_of_dvd _ h).resolve_left
      (mt orderOf_eq_one_iff.mp e))
  obtain ⟨k,r,_,w,j⟩ := prime_type v
  have m : f a ∈ centralizer ({f g} : Set (Perm X)) := by
    rw [mem_centralizer_iff]
    rintro _ (l : _ = f g)
    rw [l]
    exact (t.symm.map f).eq
  have d := (centralizer ({f g} : Set (Perm X))).orderOf_dvd_natCard m
  rw [j,show k=1 by omega,Nat.factorial_eq_one.mpr (by omega :
    Nat.card (Function.fixedPoints (f g)) ≤ 1),orderOf_injective _ b,p] at d
  exact (by decide : ¬2 ∣ 1*23^1*Nat.factorial 1) d

end QIso.Supplement.Witt
