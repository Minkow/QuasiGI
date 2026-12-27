import Supplement.Chamber.Panel

/-!
# Recognizing the unordered pair of negative simple roots

An overgroup of the Borel meeting the opposite subgroup
nontrivially contains a negative simple root group. Intersecting
with the two panels recovers the two minimal possibilities.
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

omit [Finite G] in
theorem aut_normalizer (a : MulAut G) (H : Subgroup G) :
    a • H.normalizer = (a • H : Subgroup G).normalizer := by
  ext x
  obtain ⟨y,rfl⟩ := a.surjective x
  rw [aut_mem,←move_iff,←move_iff,←aut_move]
  exact ⟨congrArg (a • ·),smul_left_cancel a⟩

theorem preserves_b {a : MulAut G} (m : a ∈ D.both) : a • D.B = D.B := by
  rw [←D.normalizer,aut_normalizer,((D.mem_both).mp m).1]

variable [Finite K] [Finite F]

theorem preserves_t {a : MulAut G} (m : a ∈ D.both) : a • C.t.range = C.t.range := by
  obtain ⟨u,v⟩ := D.mem_both.mp m
  rw [←D.diagonal,aut_inf,aut_normalizer,aut_normalizer,u,v]

theorem detect {H : Subgroup G} (b : D.B ≤ H) {x : G}
    (k : x ∈ D.V ⊓ H) (n : x ≠ 1) : ∃ i, C.neg i ≤ D.V ⊓ H := by
  have w : x ∉ D.B := fun m => n (mem_bot.mp
    ((le_of_eq D.polar') (show x ∈ D.V ⊓ D.B from ⟨k.1,m⟩)))
  obtain ⟨u,t,i,h⟩ := D.has_negative w
  have g := H.mul_mem (b t) k.2
  refine ⟨i,le_inf (D.negatives i) (h.trans ?_)⟩
  exact (move_le _ (D.u_le.trans b)).trans (le_of_eq (move_iff.mpr (le_normalizer g)))

theorem detect_image {a : MulAut G} (m : a ∈ D.both) (i : Bool) :
    ∃ j, C.neg j ≤ a • C.neg i := by
  have b : D.B ≤ a • D.wall i := by
    simpa only [D.preserves_b m] using aut_le a (D.b_wall i)
  have e : a • C.neg i = D.V ⊓ a • D.wall i := by
    rw [←D.wall_root,aut_inf,(D.mem_both.mp m).2]
  have n : 1 < Nat.card (a • C.neg i : Subgroup G) := by rw [aut_card]; exact neg_large i
  letI := Finite.one_lt_card_iff_nontrivial.mp n
  obtain ⟨x,t⟩ := exists_ne (1 : (a • C.neg i : Subgroup G))
  rw [e]
  exact D.detect b (x := x.val) (e ▸ x.property) (fun h => t (Subtype.ext h))

omit [Finite G] in
theorem independent (C : Coroots L G) (size : 2 < Nat.card K) :
    C.pos true ⊓ C.pos false = ⊥ := by
  letI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
  obtain ⟨a,n⟩ := exists_ne (1 : Kˣ)
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨x,rfl⟩,⟨y,k⟩⟩
  have e : C.right.X y = C.left.X x := k
  have h := C.pinning.left_weight (a,1) x
  change MulAut.conj _ (C.left.X x) = C.left.X (↑a * x) at h
  rw [←e] at h
  have b : MulAut.conj (C.pinning.d (a,1)) (C.right.X y) = C.right.X y := by
    simpa [Coroots.pinning] using C.pinning.right_weight (a,1) y
  have v : C.left.X x = C.left.X (↑a*x) := e.symm.trans (b.symm.trans h)
  have z : x = 0 := by
    by_contra l
    exact n (Units.ext (mul_right_cancel₀ l ((C.left.inj v).symm.trans (one_mul x).symm)))
  exact mem_bot.mpr (z ▸ C.left.zero)

variable (size : 2 < Nat.card K)
include size

theorem distinguish (C : Coroots L G) {i j : Bool} (h : C.neg i ≤ C.neg j) : i = j := by
  by_contra n
  rw [←C.opposite,←C.opposite,move,move,pointwise_smul_le_pointwise_smul_iff] at h
  have e : C.pos i ⊓ C.pos j = ⊥ := by
    cases i <;> cases j
    · exact (n rfl).elim
    · rw [inf_comm]; exact independent C size
    · exact independent C size
    exact (n rfl).elim
  rw [inf_eq_left.mpr h] at e
  letI := C.pos_nontrivial i
  exact Finite.one_lt_card.ne (card_eq_one.mpr e).symm

theorem negatives_perm {a : MulAut G} (m : a ∈ D.both) (i : Bool) :
    ∃ j, a • C.neg i = C.neg j := by
  obtain ⟨j,t⟩ := D.detect_image m i
  obtain ⟨k,r⟩ := D.detect_image (D.both.inv_mem m) j
  have h := aut_le a r
  rw [smul_inv_smul] at h
  have d : k = i := distinguish size C (pointwise_smul_le_pointwise_smul_iff.mp (h.trans t))
  exact ⟨j,le_antisymm (d ▸ h) t⟩

theorem positives_perm {a : MulAut G} (m : a ∈ D.both) (i : Bool) :
    ∃ j, a • C.pos i = C.pos j := by
  let w := MulAut.conj C.longest
  have r : w • D.U = D.V := rfl
  have s : w • D.V = D.U := D.exchange
  obtain ⟨p,q⟩ := D.mem_both.mp m
  have k : w*a*w⁻¹ ∈ D.both := by
    apply D.mem_both.mpr
    have y : w⁻¹ • D.U = D.V := inv_smul_eq_iff.mpr s.symm
    have z : w⁻¹ • D.V = D.U := inv_smul_eq_iff.mpr r.symm
    rw [mul_smul,mul_smul,y,q,s,mul_smul,mul_smul,z,p,r]
    exact ⟨rfl,rfl⟩
  obtain ⟨j,e⟩ := D.negatives_perm size k i
  refine ⟨j,smul_left_cancel w ?_⟩
  have d (l : Bool) : w • C.pos l = C.neg l := C.opposite l
  rwa [←d i,←d j,mul_smul,mul_smul,inv_smul_smul] at e

end Gallery

end QIso.Supplement.Hexagon
