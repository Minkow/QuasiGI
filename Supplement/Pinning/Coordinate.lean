import Supplement.Pinning.String

/-!
# Reading the field action from a commutator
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

variable [Fintype I] [Finite K] {i j : I} (e : P.Edge i j)

omit [Finite K] in
include e in
theorem value (a : Kˣ) (t : K) :
    MulAut.conj (D.R i).s (MulAut.conj ((D.R i).scale a⁻¹) ((D.R j).X t)) =
      ⁅(D.R i).X a,(D.R j).X t⁆ := by
  rw [←MulAut.mul_apply,←map_mul,←Pin.reverse]
  exact D.string a (P.root j) e (D.X_here j t)

include e in
theorem exists_entry (a t : K) :
    ∃ v, MulAut.conj (D.R i).s ((D.R j).X v) = ⁅(D.R i).X a,(D.R j).X t⁆ := by
  by_cases k : a = 0
  · exact ⟨0,by simp [k,commutatorElement_def]⟩
  let b := Units.mk0 a k
  have m := move_intro ((D.R i).scale b⁻¹) ((D.R j).X_mem t)
  rw [(D.neighbors e _).1] at m
  obtain ⟨v,u⟩ := m
  exact ⟨v,(congrArg (MulAut.conj (D.R i).s) u).trans (D.value e b t)⟩

def entryAt (a t : K) : K := Classical.choose (D.exists_entry e a t)

theorem coordinate (a t : K) :
    MulAut.conj (D.R i).s ((D.R j).X (D.entryAt e a t)) = ⁅(D.R i).X a,(D.R j).X t⁆ :=
  Classical.choose_spec (D.exists_entry e a t)

theorem scale_entry (a : Kˣ) (t : K) :
    MulAut.conj ((D.R i).scale a⁻¹) ((D.R j).X t) = (D.R j).X (D.entryAt e a t) :=
  (MulAut.conj (D.R i).s).injective ((D.value e a t).trans (D.coordinate e a t).symm)

theorem entry_zero (t : K) : D.entryAt e 0 t = 0 := by
  apply (D.R j).inj
  apply (MulAut.conj (D.R i).s).injective
  simp [D.coordinate e,commutatorElement_def]

theorem entry_one (t : K) : D.entryAt e 1 t = t := by
  apply (D.R j).inj
  simpa only [inv_one,Weight.scale_one,map_one,MulAut.one_apply,Units.val_one] using
    (D.scale_entry e 1 t).symm

private theorem expand {x y g : G} (h : Commute x ⁅y,g⁆) :
    ⁅x*y,g⁆ = ⁅y,g⁆ * ⁅x,g⁆ := by
  apply mul_right_cancel (b := g)
  rw [←Pin.subtract,map_mul,MulAut.mul_apply,Pin.subtract (x := y),
    map_mul,show MulAut.conj x ⁅y,g⁆ = ⁅y,g⁆ from h.mul_inv_cancel,Pin.subtract (x := x),
    mul_assoc]

theorem entry_add (a b t : K) :
    D.entryAt e (a+b) t = D.entryAt e a t + D.entryAt e b t := by
  have d := D.upper _ _ (P.root i) (P.root j) e
    (commutator_mem_commutator (D.X_here i a) (D.X_here j t))
  have k := D.commute _ _ (P.root i) (P.add_root (P.root i) (P.root j) e)
    (by rw [map_add,P.base,show P.B (simple i) (simple j) = -1 from e]; decide)
    _ (D.X_here i b) _ d
  apply (D.R j).inj
  apply (MulAut.conj (D.R i).s).injective
  rw [D.coordinate,(D.R j).plus,map_mul,D.coordinate,D.coordinate,add_comm a b,
    (D.R i).plus,expand k]

theorem entry_compose (a b : Kˣ) (t : K) :
    D.entryAt e (↑(a*b)) t = D.entryAt e a (D.entryAt e b t) := by
  apply (D.R j).inj
  rw [←D.scale_entry,←D.scale_entry,←D.scale_entry,mul_comm a b,mul_inv_rev,
    Weight.scale_mul,map_mul,MulAut.mul_apply]

end LocalData

end QIso.Supplement.SimplyLaced
