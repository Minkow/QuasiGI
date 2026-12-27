import Supplement.Split.Separation
import Supplement.Fork.Roots

/-!
# A single nonidentity parameter suffices for surjectivity

Injectivity follows from the centralizer test. The target and
source groups have equal order. The argument assumes neither a
choice of signs nor a formula for the structure constants.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

variable [Fintype I] {x y : Vector I} {g : G}

private theorem equal {g a b : G} (k : ⁅g,a⁆ = ⁅g,b⁆) : Commute g (a⁻¹*b) := by
  have e : ∀ c : G, MulAut.conj g c = ⁅g,c⁆ * c := by
    intro c
    rw [commutatorElement_def,inv_mul_cancel_right,MulAut.conj_apply]
  have h : MulAut.conj g (a⁻¹*b) = a⁻¹*b := by
    rw [map_mul,map_inv,e a,e b,k,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rwa [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at h

variable [Finite K]

theorem onto (r : P.Root x) (s : P.Root y) (k : P.B x y = -1)
    (a : g ∈ D.A x) (n : g ≠ 1) : ∀ z ∈ D.A (x+y), ∃ t ∈ D.A y, ⁅g,t⁆ = z := by
  let f : D.A y → D.A (x+y) := fun t =>
    ⟨⁅g,(t:G)⁆,D.upper _ _ r s k (commutator_mem_commutator a t.property)⟩
  have i : Function.Injective f := by
    intro t u e
    have h := D.detects r s k a n
      ((D.A y).mul_mem ((D.A y).inv_mem t.property) u.property) (equal (congrArg Subtype.val e))
    exact Subtype.ext (inv_mul_eq_one.mp h)
  have c := D.size (P.add_root r s k)
  letI : Finite (D.A (x+y)) := Nat.finite_of_card_ne_zero (c.trans_ne Nat.card_pos.ne')
  have b := i.bijective_of_nat_card_le (by rw [c,D.size s])
  intro z hz
  obtain ⟨t,h⟩ := b.2 ⟨z,hz⟩
  exact ⟨t,t.property,congrArg Subtype.val h⟩

omit [Finite K] in
theorem element (e : P.Root x) : ∃ g ∈ D.A x, g ≠ 1 := by
  obtain ⟨R,h⟩ := D.axis e
  exact ⟨R.X 1,h.pos ▸ R.X_mem 1,fun k => one_ne_zero (R.inj (k.trans R.zero.symm))⟩

theorem bracket (r : P.Root x) (s : P.Root y) (k : P.B x y = -1) :
    ⁅D.A x,D.A y⁆ = D.A (x+y) := by
  apply le_antisymm (D.upper _ _ r s k)
  intro z hz
  obtain ⟨g,m,n⟩ := D.element r
  obtain ⟨t,b,rfl⟩ := D.onto r s k m n z hz
  exact commutator_mem_commutator m b

def roots : Roots P K G where
  frame := D.frame
  A := D.A
  pos := D.pos
  neg := D.neg
  motion := D.motion
  bracket := fun _ _ r s k => (D.bracket r s k).ge

end LocalData

end QIso.Supplement.SimplyLaced
