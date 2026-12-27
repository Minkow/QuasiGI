import Supplement.OctagonOuter.Panel
import Supplement.Chamber.Recover

/-!
# Recognizing the signed endpoints intrinsically

Every nontrivial intersection with the opposite subgroup
over the Borel contains a negative simple root group. The
two candidates are incomparable and their orders differ.
A conjugation by the long element then treats the positive roots.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon MulAction
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals) [Finite F] [Finite G]
include D

theorem detect {H : Subgroup G} (b : P.borel ≤ H) {x : G}
    (m : x ∈ P.V ⊓ H) (n : x ≠ 1) : ∃ i, P.neg i ≤ P.V ⊓ H := by
  have e : x ∉ P.borel := fun t => n
    (mem_bot.mp (D.polar.le (show x ∈ P.V ⊓ P.borel from ⟨m.1,t⟩)))
  obtain ⟨y,h,i,u⟩ := D.descent_of_outside e
  exact ⟨i,le_inf (D.neg_le i) (u.trans ((move_le _ (P.U_le.trans b)).trans
    (move_iff.mpr (le_normalizer (H.mul_mem (b h) m.2))).le))⟩

theorem image {a : MulAut G} (t : a ∈ P.both) (i : Bool) :
    ∃ j, P.neg j ≤ a • P.neg i := by
  obtain ⟨u,v⟩ := (Opposition.mem_pair _ _).mp t
  have b : a • P.borel = P.borel := by rw [←D.normalizer,Gallery.aut_normalizer,u]
  let H := P.borel ⊔ P.neg i
  have k : P.borel ≤ a • H := b.ge.trans (aut_le _ le_sup_left)
  have e : a • P.neg i = P.V ⊓ a • H := by rw [←D.recover i,aut_inf,v]
  have h : 1 < Nat.card (a • P.neg i : Subgroup G) := by
    rw [aut_card,P.neg_size]
    exact P.nontrivial i
  letI := Finite.one_lt_card_iff_nontrivial.mp h
  obtain ⟨x,n⟩ := exists_ne (1 : (a • P.neg i : Subgroup G))
  rw [e]
  exact D.detect k (x := x.val) (e.le x.property) (fun r => n (Subtype.ext r))

theorem neg_le_neg {i j : Bool} (k : P.neg i ≤ P.neg j) : i = j := by
  rw [←D.opposite,←D.opposite] at k
  exact P.pos_le (pointwise_smul_le_pointwise_smul_iff.mp k)

theorem negative {a : MulAut G} (m : a ∈ P.both) (i : Bool) : a • P.neg i = P.neg i := by
  obtain ⟨j,t⟩ := D.image m i
  obtain ⟨k,r⟩ := D.image (P.both.inv_mem m) j
  have h := aut_le a r
  rw [smul_inv_smul] at h
  have d : k = i := D.neg_le_neg (pointwise_smul_le_pointwise_smul_iff.mp (h.trans t))
  subst k
  have e := le_antisymm h t
  have q : i = j := by
    apply P.lex
    rw [←P.neg_size,←P.neg_size,←aut_card a (P.neg i),e]
  rwa [←q] at e

theorem positive_end {a : MulAut G} (m : a ∈ P.both) (i : Bool) :
    a • P.pos i = P.pos i := by
  let w := MulAut.conj P.long
  have r : w • P.U = P.V := rfl
  have s : w • P.V = P.U := D.exchange
  obtain ⟨u,v⟩ := (Opposition.mem_pair _ _).mp m
  have h : w*a*w⁻¹ ∈ P.both := by
    apply (Opposition.mem_pair _ _).mpr
    have y : w⁻¹ • P.U = P.V := inv_smul_eq_iff.mpr s.symm
    have z : w⁻¹ • P.V = P.U := inv_smul_eq_iff.mpr r.symm
    rw [mul_smul,mul_smul,y,v,s,mul_smul,mul_smul,z,u,r]
    exact ⟨rfl,rfl⟩
  have d : w • P.pos i = P.neg i := D.opposite i
  apply smul_left_cancel w
  simpa only [←d,mul_smul,inv_smul_smul] using D.negative h i

end Link.Intervals

end QIso.Supplement.Octagon
