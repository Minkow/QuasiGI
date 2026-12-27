import Supplement.Chamber.Sylow
import Supplement.Unital.Double

/-!
# Fixing an ordered pair up to inner automorphisms

Every automorphism carries the two opposite Sylow subgroups
to a disjoint pair. Conjugacy aligns the first, and the open
cell aligns the second. Only the torus then remains among the
inner representatives.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

open Factors

def both : Subgroup (MulAut G) := stabilizer (MulAut G) D.U ⊓ stabilizer (MulAut G) D.V

omit [Finite G] in
theorem mem_both {a : MulAut G} : a ∈ D.both ↔ a • D.U = D.U ∧ a • D.V = D.V :=
  and_congr mem_stabilizer_iff mem_stabilizer_iff

variable [Finite K] [Finite F]

theorem align (a : MulAut G) : ∃ g : G, MulAut.conj g * a ∈ D.both := by
  obtain ⟨p,hp⟩ := CharP.exists F
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let P := D.sylow p
  let Q := C.longest • P
  obtain ⟨g,h⟩ := exists_smul_eq G (a • P) P
  let f := MulAut.conj g * a
  have e : f • P = P := by rw [show f = _ from rfl,mul_smul,←Sylow.smul_def,h]
  have b : f • D.U = D.U := congrArg Sylow.toSubgroup e
  obtain ⟨w,j⟩ := exists_smul_eq G P (f • Q)
  have d : move w D.U = f • D.V := congrArg Sylow.toSubgroup j
  have l : D.U ⊓ move w D.U = ⊥ := by
    rw [d,←b,←aut_inf]
    change f • (D.U ⊓ move C.longest D.U) = _
    rw [D.disjoint,Subgroup.smul_bot]
  obtain ⟨t,m,n⟩ := D.opposite_move l
  have z : f • D.V = MulAut.conj t • D.V := d.symm.trans n
  have y : MulAut.conj t • D.U = D.U := move_iff.mpr (D.b_norm m)
  refine ⟨t⁻¹*g,?_⟩
  rw [D.mem_both,map_mul,map_inv,mul_assoc]
  change ((MulAut.conj t)⁻¹*f) • D.U = D.U ∧ ((MulAut.conj t)⁻¹*f) • D.V = D.V
  constructor <;> rw [mul_smul]
  · exact inv_smul_eq_iff.mpr (b.trans y.symm)
  exact inv_smul_eq_iff.mpr z

theorem polar : D.U ⊓ D.V.normalizer = ⊥ := by
  obtain ⟨p,hp⟩ := CharP.exists F
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let P := D.sylow p
  let Q := C.longest • P
  exact (P.isPGroup'.inf_normalizer_sylow Q).trans D.disjoint

theorem diagonal : D.U.normalizer ⊓ D.V.normalizer = C.t.range := by
  apply le_antisymm _ (le_inf D.torus D.torus_opposite)
  intro x m
  obtain ⟨u,k,t,r,rfl⟩ := D.decomp (D.normalizer ▸ (show x ∈ D.U.normalizer from m.1))
  have y : u ∈ D.V.normalizer :=
    (D.V.normalizer.mul_mem_cancel_right (D.torus_opposite r)).mp m.2
  rw [mem_bot.mp ((le_of_eq D.polar) (show u ∈ D.U ⊓ D.V.normalizer from ⟨k,y⟩)),one_mul]
  exact r

theorem inner (g : G) : MulAut.conj g ∈ D.both ↔ g ∈ C.t.range := by
  rw [D.mem_both,←D.diagonal,mem_inf]
  exact and_congr move_iff move_iff

include D in
theorem outer [IsSolvable D.both] : IsSolvable (Out G) := by
  let q := QuotientGroup.mk' (inners G)
  apply solvable_of_surjective (f := q.comp D.both.subtype)
  intro z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (inners G) z
  obtain ⟨g,m⟩ := D.align a
  have b : q (MulAut.conj g) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩
  exact ⟨⟨_,m⟩,show q (MulAut.conj g * a) = q a by rw [map_mul,b,one_mul]⟩

theorem both_index : D.both.index ≤ C.t.range.index := by
  let r : G ⧸ C.t.range → MulAut G ⧸ D.both := Quotient.lift
    (fun g => QuotientGroup.mk (MulAut.conj g)) (by
      intro x y h
      apply QuotientGroup.eq.mpr
      rw [←map_inv,←map_mul,D.inner]
      exact QuotientGroup.eq.mp (Quotient.sound h))
  have s : Function.Surjective r := by
    intro z
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨g,t⟩ := D.align a
    refine ⟨QuotientGroup.mk g⁻¹,QuotientGroup.eq.mpr ?_⟩
    rwa [map_inv,inv_inv]
  exact Nat.card_le_card_of_surjective r s

theorem aut_size {b : ℕ} (m : Nat.card D.both ≤ Nat.card C.t.range*b) :
    Nat.card (MulAut G) ≤ Nat.card G*b := by
  rw [←D.both.index_mul_card]
  apply (Nat.mul_le_mul D.both_index m).trans
  rw [←mul_assoc,C.t.range.index_mul_card]

end Gallery

end QIso.Supplement.Hexagon
