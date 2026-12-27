import Supplement.MixedPair.Words
import Supplement.MixedPair.Regular

/-!
# Recovering an end root without any nonidentity unit

The commutator of the two words isolates their common factor.
The first generator separates by the coprime exponents two
and three.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

namespace Binary

theorem remove {x y d : G} (a : Commute x d) (b : Commute y d) :
    ⁅d*x,y*d⁆ = ⁅x,y⁆ := by
  have h : Commute d (y*x⁻¹) := b.symm.mul_right a.symm.inv_right
  calc
    ⁅d*x,y*d⁆ = x * (d * (y*x⁻¹) * d⁻¹) * y⁻¹ := by
      rw [a.symm.eq,commutatorElement_def]
      group
    _ = ⁅x,y⁆ := by rw [h.mul_inv_cancel,commutatorElement_def,mul_assoc x y,mul_assoc x,mul_assoc y]

theorem last [Subsingleton Kˣ] {R T : Axis K G} (e : Edge R T) {H : Subgroup G}
    (w : R.s*T.s ∈ H) (t : T.X 1*T.s ∈ H) : T.pos ≤ H := by
  have a := H.pow_mem (H.mul_mem t (H.inv_mem w)) 2
  rw [e.first_word] at a
  have b := H.pow_mem (H.mul_mem (H.inv_mem t) (H.inv_mem w)) 2
  have v : MulAut.conj (R.s*T.s) (((T.X 1*T.s)⁻¹*(R.s*T.s)⁻¹)^2) ∈ H :=
    H.mul_mem (H.mul_mem w b) (H.inv_mem w)
  rw [e.second_word] at v
  have c : ⁅R.X 1,T.X 1⁆ ∈ H := by
    rw [←remove e.commute_left e.commute_right]
    exact H.mul_mem (H.mul_mem (H.mul_mem v a) (H.inv_mem v)) (H.inv_mem a)
  exact whole T ((H.mul_mem_cancel_right c).mp a)

end Binary

open Binary
theorem Axes.Rotation.binary [Subsingleton Fˣ] [Subsingleton Kˣ] {S : Axes F K G}
    (r : S.Rotation) (e : Edge S.C S.D)
    (c : Commute (S.A.X 1) (S.D.X 1 * S.D.s)) :
    ∃ x y : G, closure {x,y} = ⊤ := by
  let t := S.D.X 1 * S.D.s
  let x := S.A.X 1 * t
  let H := closure ({x,S.n} : Set G)
  refine ⟨x,S.n,?_⟩
  have a : x ∈ H := subset_closure (Set.mem_insert _ _)
  have n : S.n ∈ H := subset_closure (Or.inr rfl)
  have k : S.A.X 1 ^ 3 = S.A.X 1 := by rw [pow_succ,sq,x_two,one_mul]
  obtain ⟨m,h⟩ := separate k (cube S.D) c a
  have u := whole S.A m
  exact r.full n u (Binary.last e (r.last_turns n u) h)

end QIso.Supplement.MixedPair
