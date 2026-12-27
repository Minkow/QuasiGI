import Supplement.Split.Linear
import Supplement.Paired.Degree

/-!
# The paired directions of a simple root

The complementary root z-x realizes an arbitrary value of
the coordinate indexed by x and leaves all other coordinates
zero. The same diagonal actions fuse the nonzero central values.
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

open Fusion Multiplicative

def line (T : Axis K G) : Multiplicative K →* G where
  toFun a := T.X a.toAdd
  map_one' := T.zero
  map_mul' x y := T.plus x.toAdd y.toAdd

variable [Fintype I] [Finite K] {D} (C : D.roots.Cartan)
variable {z : Vector I} {T : Axis K G}
include C

theorem fused (t : D.Parameter z T) (n : 3 ≤ (P.near z).card) :
    ∀ a : K, a ≠ 0 → ∃ g : G, g * T.X 1 = T.X a * g := by
  intro a p
  obtain ⟨d,m⟩ := Finset.card_pos.mp (show 0 < (P.near z).card by omega)
  obtain ⟨r,b⟩ := P.mem_near.mp m
  obtain ⟨g,h⟩ := Acts.realize C r (Units.mk0 a p)
  have k := t.acts _ _ _ h 1
  rw [b,zpow_one,Units.val_mk0,mul_one,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at k
  exact ⟨g,k⟩

theorem directions (e : P.Root z) (n : 3 ≤ (P.near z).card) :
    ∃ U : Directions ↥(P.near z) K G, U.Independent ∧ U.Fused := by
  obtain ⟨T,t⟩ := parameter C e
  choose R r using fun i : ↥(P.near z) => parameter C (P.mem_near.mp i.property).1
  have inside : ∀ (i : ↥(P.near z)) (s : K), (R i).X s ∈ D.A i :=
    fun i s => (r i).pos ▸ (R i).X_mem s
  choose c h using fun (j : ↥(P.near z)) (s : K) (i : ↥(P.near z)) =>
    linear C e n i.property j.property (r i) t _ (inside j s)
  let U : Directions ↥(P.near z) K G := {
    line := line T
    inj := T.inj.comp toAdd.injective
    x := fun i => (R i).X
    column := c
    central := fun i s a => D.commute _ _ (P.mem_near.mp i.property).1 e
      (by rw [P.symm,(P.mem_near.mp i.property).2]; decide)
      _ (inside i s) _ (t.pos ▸ T.X_mem a.toAdd)
    bracket := fun i j a b => h j b i a }
  refine ⟨U,?_,fused C t n⟩
  intro i b
  let j : ↥(P.near z) := ⟨z-i.val,P.partner e i.property⟩
  have p : i.val + j.val = z := add_sub_cancel _ _
  have f : T.X b ∈ D.A (i.val + j.val) := by rw [p,←t.pos]; exact T.X_mem b
  have m : (R i).X 1 ≠ 1 := fun v => one_ne_zero ((R i).inj (v.trans (R i).zero.symm))
  obtain ⟨y,w,u⟩ := D.onto (P.mem_near.mp i.property).1 (P.mem_near.mp j.property).1
    (P.paired i.property p) (inside i 1) m _ f
  rw [←(r j).pos] at w
  obtain ⟨s,rfl⟩ := w
  refine ⟨j,s,?_,?_⟩
  · rw [h,one_mul] at u
    exact T.inj u
  intro k l
  have b' : k.val+j.val ≠ z := fun v => l (Subtype.ext (add_right_cancel (v.trans p.symm)))
  have a := D.commute _ _ (P.mem_near.mp k.property).1 (P.mem_near.mp j.property).1
    (P.apart e k.property j.property b') _ (inside k 1) _ (inside j s)
  have g := commutatorElement_eq_one_iff_commute.mpr a
  rw [h,one_mul] at g
  exact T.inj (g.trans T.zero.symm)

end LocalData

end QIso.Supplement.SimplyLaced
