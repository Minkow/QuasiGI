import Supplement.Gallery.Data

/-!
# A divisor along a minimal gallery

At each ascent the current intersection factors uniquely as a
retained subgroup times the next simple root group. The reflection
embeds the retained subgroup into the next intersection. This
gives divisibility before any assumption on the characteristic.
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
theorem product_card {H M R : Subgroup G} (a : M ≤ H) (b : R ≤ H)
    (triv : ∀ x ∈ M, x ∈ R → x = 1)
    (onto : ∀ x ∈ H, ∃ y ∈ M, ∃ z ∈ R, y*z = x) :
    Nat.card H = Nat.card M * Nat.card R := by
  let f (p : M × R) : H := ⟨p.1.val*p.2.val,H.mul_mem (a p.1.property) (b p.2.property)⟩
  have i : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,t⟩ e
    have h : x.val*y.val = z.val*t.val := congrArg Subtype.val e
    have j : z.val⁻¹*x.val = t.val*y.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,←mul_assoc,←h,mul_inv_cancel_right]
    have k := triv _ (M.mul_mem (M.inv_mem z.property) x.property)
      (by rw [j]; exact R.mul_mem t.property (R.inv_mem y.property))
    have w := inv_mul_eq_one.mp k
    rw [w] at h
    exact Prod.ext (Subtype.ext w.symm) (Subtype.ext (mul_left_cancel h))
  have s : Function.Surjective f := by
    rintro ⟨x,m⟩
    obtain ⟨y,r,z,t,e⟩ := onto x m
    exact ⟨(⟨y,r⟩,⟨z,t⟩),Subtype.ext e⟩
  rw [←Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f ⟨i,s⟩).symm

def overlap (g : G) := D.U ⊓ move g D.U

theorem strip_factor {g : G} {i : Bool} (r : C.pos i ≤ move g D.U) :
    Nat.card (D.overlap g) =
      Nat.card (D.overlap g ⊓ move (C.turn i)⁻¹ D.U : Subgroup G) * Nat.card (C.pos i) := by
  have b : C.pos i ≤ D.overlap g := le_inf (D.roots _) r
  apply product_card inf_le_left b
  · intro x m t
    have h : C.turn i * x * (C.turn i)⁻¹ ∈ D.U := by
      simpa only [inv_inv] using move_mem.mp m.2
    have k := move_intro (C.turn i) t
    rw [C.swap] at k
    have v := mem_bot.mp ((le_of_eq (D.signs i)) (show _ ∈ D.U ⊓ C.neg i from ⟨h,k⟩))
    exact (MulAut.conj (C.turn i)).injective (v.trans (map_one _).symm)
  intro x m
  obtain ⟨v,t,z,k,h,p⟩ := D.strip i x m.1
  refine ⟨v,⟨?_,?_⟩,z,k,h⟩
  · rw [←h] at m
    exact ((D.overlap g).mul_mem_cancel_right (b k)).mp m
  change v ∈ move (C.turn i)⁻¹ D.U
  rw [move_mem,inv_inv]
  exact p

theorem step_dvd {g : G} {i : Bool} (r : C.pos i ≤ move g D.U) :
    Nat.card (D.overlap g) ∣ Nat.card (D.overlap (C.turn i*g)) * Nat.card (C.pos i) := by
  let M := D.overlap g ⊓ move (C.turn i)⁻¹ D.U
  have h : move (C.turn i) M ≤ D.overlap (C.turn i*g) := by
    have a := move_le (C.turn i) (show M ≤ move (C.turn i)⁻¹ D.U from inf_le_right)
    rw [←move_mul,mul_inv_cancel,move_one] at a
    apply le_inf a
    rw [move_mul]
    exact move_le _ (inf_le_left.trans inf_le_right)
  rw [D.strip_factor r]
  have k := card_dvd_of_le h
  rw [move_card] at k
  exact mul_dvd_mul k dvd_rfl

end Gallery

end QIso.Supplement.Hexagon
