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
namespace Opposition
open Factors

def orderedPair (U V : Subgroup G) : Subgroup (MulAut G) :=
  stabilizer (MulAut G) U ⊓ stabilizer (MulAut G) V

theorem mem_pair (U V : Subgroup G) {a : MulAut G} :
    a ∈ orderedPair U V ↔ a • U = U ∧ a • V = V :=
  and_congr mem_stabilizer_iff mem_stabilizer_iff

theorem align [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) (w₀ : G)
    (opposed : P.toSubgroup ⊓ move w₀ P.toSubgroup = ⊥)
    (h' : ∀ w : G, P.toSubgroup ⊓ move w P.toSubgroup = ⊥ →
      ∃ t ∈ P.toSubgroup.normalizer,
        move w P.toSubgroup = move t (move w₀ P.toSubgroup))
    (a : MulAut G) : ∃ g : G, MulAut.conj g * a ∈ orderedPair P.toSubgroup (move w₀ P.toSubgroup) := by
  let V := move w₀ P.toSubgroup
  let Q := w₀ • P
  obtain ⟨g,h⟩ := exists_smul_eq G (a • P) P
  let f := MulAut.conj g * a
  have e : f • P = P := by rw [show f = _ from rfl,mul_smul,←Sylow.smul_def,h]
  have b : f • P.toSubgroup = P.toSubgroup := congrArg Sylow.toSubgroup e
  obtain ⟨w,j⟩ := exists_smul_eq G P (f • Q)
  have d : move w P.toSubgroup = f • V := congrArg Sylow.toSubgroup j
  have l : P.toSubgroup ⊓ move w P.toSubgroup = ⊥ := by
    rw [d,←b,←aut_inf]
    change f • (P.toSubgroup ⊓ move w₀ P.toSubgroup) = _
    rw [opposed,Subgroup.smul_bot]
  obtain ⟨t,m,n⟩ := h' w l
  have z : f • V = MulAut.conj t • V := d.symm.trans n
  have y : MulAut.conj t • P.toSubgroup = P.toSubgroup := move_iff.mpr m
  refine ⟨t⁻¹*g,?_⟩
  rw [map_mul,map_inv,mul_assoc]
  apply (mem_pair _ _).mpr
  change ((MulAut.conj t)⁻¹*f) • P.toSubgroup = P.toSubgroup ∧ ((MulAut.conj t)⁻¹*f) • V = V
  constructor <;> rw [mul_smul]
  · exact inv_smul_eq_iff.mpr (b.trans y.symm)
  exact inv_smul_eq_iff.mpr z

variable {A : Subgroup (MulAut G)}

theorem outer [IsSolvable A] (h : ∀ a : MulAut G, ∃ g, MulAut.conj g * a ∈ A) :
    IsSolvable (Out G) := by
  let q := QuotientGroup.mk' (inners G)
  apply solvable_of_surjective (f := q.comp A.subtype)
  intro z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (inners G) z
  obtain ⟨g,m⟩ := h a
  have b : q (MulAut.conj g) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩
  exact ⟨⟨_,m⟩,show q (MulAut.conj g * a) = q a by rw [map_mul,b,one_mul]⟩

theorem index [Finite G] (align : ∀ a : MulAut G, ∃ g, MulAut.conj g * a ∈ A)
    {T : Subgroup G} (inside : ∀ {g}, g ∈ T → MulAut.conj g ∈ A) : A.index ≤ T.index := by
  let r : G ⧸ T → MulAut G ⧸ A := Quotient.lift
    (fun g => QuotientGroup.mk (MulAut.conj g)) (by
      intro x y h
      apply QuotientGroup.eq.mpr
      rw [←map_inv,←map_mul]
      apply inside
      exact QuotientGroup.eq.mp (Quotient.sound h))
  have s : Function.Surjective r := by
    intro z
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨g,t⟩ := align a
    refine ⟨QuotientGroup.mk g⁻¹,QuotientGroup.eq.mpr ?_⟩
    rwa [map_inv,inv_inv]
  exact Nat.card_le_card_of_surjective r s

end Opposition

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
  apply Opposition.align P C.longest D.disjoint _ a
  intro g h
  obtain ⟨t,m,k⟩ := D.opposite_move h
  exact ⟨t,D.b_norm m,k⟩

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
  exact Opposition.outer D.align

theorem both_index : D.both.index ≤ C.t.range.index := by
  exact Opposition.index D.align (fun {g} => (D.inner g).mpr)

theorem aut_size {b : ℕ} (m : Nat.card D.both ≤ Nat.card C.t.range*b) :
    Nat.card (MulAut G) ≤ Nat.card G*b := by
  rw [←D.both.index_mul_card]
  apply (Nat.mul_le_mul D.both_index m).trans
  rw [←mul_assoc,C.t.range.index_mul_card]

end Gallery

end QIso.Supplement.Hexagon
