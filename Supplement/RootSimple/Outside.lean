import Supplement.RootSimple.Core
import Supplement.RootSimple.Torsion

/-!
# The image of an opposite simple root drops into a p-group

Use one nonidentity kernel element outside the Borel.
Bruhat descent places the image of an opposite root in
the image of the positive subgroup. This locates the
reflection in that same p-group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {H : Type v} [Group H]
namespace Gallery
variable (D : Gallery C) [Finite G] [Finite K] [Finite F]
include D
variable {π : G →* H}

theorem dropped (n : π.ker ≠ ⊥) : ∃ i, π (C.turn i) ∈ D.U.map π := by
  obtain ⟨x,m,v⟩ := Set.not_subset.mp (show ¬ π.ker ≤ D.B from fun h => n (D.trivial_inside h))
  obtain ⟨b,r,i,t⟩ := D.has_negative v
  have fall : ∀ y ∈ C.neg i, π y ∈ D.U.map π := by
    intro y e
    obtain ⟨z,k,w⟩ := t e
    have j := move_intro b k
    rw [move_iff.mpr (D.b_norm r)] at j
    change b*x*z*(b*x)⁻¹ = y at w
    refine ⟨_,j,?_⟩
    simp only [←w,map_mul,map_inv,MonoidHom.mem_ker.mp m,mul_one]
  have a := C.unit_mem i
  have p : π (C.unitRoot i) ∈ D.U.map π := ⟨_,D.roots i a,rfl⟩
  have q := move_intro (C.turn i) a
  rw [C.first,C.swap] at q
  refine ⟨i,?_⟩
  rw [C.move_unit i,map_mul,map_mul]
  exact (D.U.map π).mul_mem ((D.U.map π).mul_mem p (fall _ q)) p

theorem image_primary (π : G →* H) (p : ℕ) [CharP F p] : IsPGroup p (D.U.map π) := by
  obtain ⟨_,h⟩ := D.positive_power p
  exact (show IsPGroup p D.U from IsPGroup.of_card h).map π

theorem kill_turn (odd : ¬CharP F 2) (n : π.ker ≠ ⊥) : ∃ i, π (C.turn i) = 1 := by
  obtain ⟨p,hp⟩ := CharP.exists F
  have v : p.Coprime 2 := by
    apply (CharP.char_is_prime F p).coprime_iff_not_dvd.mpr
    intro f
    have q := (Nat.prime_two.eq_one_or_self_of_dvd p f).resolve_left (CharP.char_is_prime F p).ne_one
    exact odd (q ▸ hp)
  obtain ⟨i,u⟩ := D.dropped n
  exact ⟨i,p_image (D.image_primary π p) (show p.Coprime 4 from v.mul_right v) u
    (by rw [←map_pow,C.turn_four,map_one])⟩

theorem identify_turn [CharP F 2] (n : π.ker ≠ ⊥) :
    ∃ i, π (C.turn i) = π (C.unitRoot i) := by
  obtain ⟨i,u⟩ := D.dropped n
  have v : π (C.unitRoot i) ∈ D.U.map π := ⟨_,D.roots i (C.unit_mem i),rfl⟩
  have k := (D.U.map π).mul_mem u ((D.U.map π).inv_mem v)
  exact ⟨i,mul_inv_eq_one.mp (p_image (D.image_primary π 2) (by decide : Nat.Coprime 2 3) k
    (by rw [←map_inv,←map_mul,←map_pow,C.turn_three,map_one]))⟩

end Gallery

end QIso.Supplement.Hexagon
