import Supplement.Chamber.Pair

/-!
# Recovering a simple negative root from a panel

Take the union of the Borel and one adjacent cell. Its left
stabilizer contains the Borel and the corresponding negative
root. The intersection with the opposite Sylow has at most one
element per Borel coset. Divisibility removes the extra coset.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

theorem product_bound [Finite G] {V B W : Subgroup G} (disjoint : V ⊓ B = ⊥)
    (v : V ≤ W) (l : B ≤ W) : Nat.card V * Nat.card B ≤ Nat.card W := by
  let f (p : V × B) : W :=
    ⟨p.1.val*p.2.val,W.mul_mem (v p.1.property) (l p.2.property)⟩
  have j : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,t⟩ e
    have h : x.val*y.val = z.val*t.val := congrArg Subtype.val e
    have l : z.val⁻¹*x.val = t.val*y.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,←mul_assoc,←h,mul_inv_cancel_right]
    have c : z.val⁻¹*x.val ∈ V ⊓ B :=
      ⟨V.mul_mem (V.inv_mem z.property) x.property, by
        rw [l]; exact B.mul_mem t.property (B.inv_mem y.property)⟩
    rw [disjoint] at c
    have a := inv_mul_eq_one.mp (mem_bot.mp c)
    rw [a] at h
    exact Prod.ext (Subtype.ext a.symm) (Subtype.ext (mul_left_cancel h))
  rw [←Nat.card_prod]
  exact Nat.card_le_card_of_injective _ j

theorem slice_bound [Finite G] {V B W : Subgroup G} (disjoint : V ⊓ B = ⊥) (l : B ≤ W)
    {k : ℕ} (size : Nat.card W ≤ k * Nat.card B) :
    Nat.card (V ⊓ W : Subgroup G) ≤ k := by
  have d : (V ⊓ W) ⊓ B = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ inf_le_left).trans disjoint.le)
  exact Nat.le_of_mul_le_mul_right ((product_bound d inf_le_right l).trans size) Nat.card_pos

theorem slice_exact [Finite G] {S U : Subgroup G} (a : S ≤ U) (t : 1 < Nat.card S)
    (h : Nat.card U ≤ 1 + Nat.card S) : U = S := by
  have b := card_dvd_of_le a
  apply (eq_of_le_of_card_ge a _).symm
  obtain ⟨n,e⟩ := b
  rw [e] at h ⊢
  by_contra! l
  have k : 2 ≤ n := by
    by_contra! y
    have w := Nat.mul_le_mul_left (Nat.card S) (show n ≤ 1 by omega)
    omega
  have q := Nat.mul_le_mul_left (Nat.card S) k
  omega

namespace Gallery
variable (D : Gallery C) [Finite G]

def panel (i : Bool) : Set G := (D.B : Set G) ∪ D.cell (C.turn i)

def wall (i : Bool) := stabilizer G (D.panel i)

theorem b_wall (i : Bool) : D.B ≤ D.wall i := by
  intro b m
  apply stable
  rintro x (h|h)
  · exact Or.inl (D.B.mul_mem m h)
  exact Or.inr (D.on_left m h)

theorem turn_wall (i : Bool) : C.turn i ∈ D.wall i := by
  apply stable
  rintro x (h|h)
  · exact Or.inr (D.on_right (D.contains _) h)
  have r : C.neg i ≤ move (C.turn i) D.U := by rw [←C.swap]; exact move_le _ (D.roots _)
  rcases D.cross i h (Or.inr r) with t|t
  · left
    rw [←D.initial]
    apply D.refold _ t
    rw [D.initial]
    exact D.t_le (D.turn_square i)
  exact Or.inr t

theorem neg_wall (i : Bool) : C.neg i ≤ D.wall i := by
  rw [←C.swap]
  rintro _ ⟨x,h,rfl⟩
  exact (D.wall i).mul_mem ((D.wall i).mul_mem (D.turn_wall i)
    (D.b_wall i (D.u_le (D.roots i h)))) ((D.wall i).inv_mem (D.turn_wall i))

omit [Finite G] in
theorem wall_mem (i : Bool) {x : G} (m : x ∈ D.wall i) : x ∈ D.panel i := by
  have h : x*1 ∈ x • D.panel i := Set.mem_smul_set.mpr ⟨1,Or.inl D.B.one_mem,rfl⟩
  rwa [mul_one,mem_stabilizer_iff.mp m] at h

theorem wall_size (i : Bool) :
    Nat.card (D.wall i) ≤ (1+Nat.card (C.pos i))*Nat.card D.B := by
  have r : (D.wall i : Set G) ⊆ D.panel i := fun _ => D.wall_mem i
  have s := D.step_size i 1
  rw [mul_one,D.initial] at s
  rw [add_mul,one_mul]
  exact ((Set.ncard_le_ncard r).trans (Set.ncard_union_le _ _)).trans
    (Nat.add_le_add le_rfl s)

variable [Finite K] [Finite F]

theorem polar' : D.V ⊓ D.B = ⊥ := by
  obtain ⟨p,hp⟩ := CharP.exists F
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let P := D.sylow p
  let Q := C.longest • P
  rw [←D.normalizer]
  exact (Q.isPGroup'.inf_normalizer_sylow P).trans ((inf_comm D.V D.U).trans D.disjoint)

theorem wall_bound (i : Bool) :
    Nat.card (D.V ⊓ D.wall i : Subgroup G) ≤ 1+Nat.card (C.pos i) := by
  exact slice_bound D.polar' (D.b_wall i) (D.wall_size i)

theorem wall_root (i : Bool) : D.V ⊓ D.wall i = C.neg i := by
  have a := le_inf (D.negatives i) (D.neg_wall i)
  have h := D.wall_bound i
  rw [←C.neg_size i] at h
  have t := neg_large (C := C) i
  exact slice_exact a t h

end Gallery

end QIso.Supplement.Hexagon
