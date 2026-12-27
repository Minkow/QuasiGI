import Supplement.Bruhat.Faithful
import Supplement.Lattice.Rank

/-!
# The diagonal action on a simple root group is scalar

Each simple root has a neighbor. The neighboring coroot supplies
every nonzero multiplier, so the image of the parameter one
determines the whole action even in small characteristic.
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

theorem torus_pos (g : D.torus) (i : I) : move g.val (D.R i).pos = (D.R i).pos := by
  change move g.val (D.frame.pos i) = D.frame.pos i
  rw [←D.pos,(D.torus_mem.mp g.property).1 _ (P.root i)]

theorem torus_neg (g : D.torus) (i : I) : move g.val (D.R i).negRoot = (D.R i).negRoot := by
  change move g.val (D.frame.neg i) = D.frame.neg i
  rw [←D.neg,(D.torus_mem.mp g.property).1 _ (P.neg (P.root i))]

theorem unit_value (g : D.torus) (i : I) :
    ∃ a : Kˣ, MulAut.conj g.val ((D.R i).X 1) = (D.R i).X a := by
  have p := move_intro g.val ((D.R i).X_mem 1)
  rw [D.torus_pos] at p
  obtain ⟨a,e⟩ := p
  have b : a ≠ 0 := by
    intro h
    rw [h,Axis.zero] at e
    have z := (MulAut.conj g.val).injective (show MulAut.conj g.val 1 =
      MulAut.conj g.val ((D.R i).X 1) from (map_one _).trans e)
    exact zero_ne_one ((D.R i).inj ((D.R i).zero.trans z))
  exact ⟨Units.mk0 a b,e.symm⟩

def coeff (g : D.torus) (i : I) : Kˣ := (D.unit_value g i).choose

theorem at_one (g : D.torus) (i : I) :
    MulAut.conj g.val ((D.R i).X 1) = (D.R i).X (D.coeff g i) :=
  (D.unit_value g i).choose_spec

variable [Fintype I]

include D in
theorem neighbor (S : Shape P) (i : I) : ∃ j, P.Edge i j := by
  have e : simple i ≠ total (Finset.univ : Finset I) := by
    intro d
    have b := congrArg ht d
    rw [ht_simple,ht_total,Finset.card_univ,←Nat.card_eq_fintype_card] at b
    have := (S.range D.obtuse).1
    omega
  have b := P.strict (P.root i) (P.joined_root D.obtuse S.connected) e
  rw [P.degree D.obtuse (Finset.mem_univ i)] at b
  obtain ⟨j,h⟩ := Finset.card_pos.mp (show 0 < (P.neighbors Finset.univ i).card by omega)
  exact ⟨j,(P.mem_neighbors.mp h).2⟩

variable [Finite K] {D} (C : D.roots.Cartan) (S : Shape P)
include C S

theorem scalar (g : D.torus) (i : I) (t : K) :
    MulAut.conj g.val ((D.R i).X t) = (D.R i).X (D.coeff g i * t) := by
  by_cases d : t = 0
  · simp [d]
  obtain ⟨j,b⟩ := D.neighbor S i
  let a := (Units.mk0 t d)⁻¹
  have h : ∀ x, MulAut.conj ((D.R j).scale a) ((D.R i).X x) = (D.R i).X (t*x) := by
    have k := (C.action i j a).pos
    rw [show P.B (simple i) (simple j) = -1 from b,zpow_neg_one,
      show a⁻¹ = Units.mk0 t d from inv_inv _,Units.val_mk0] at k
    exact k
  have k := (D.torus_mem.mp g.property).2 j a
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at k
  have w := h 1
  rw [mul_one] at w
  rw [←w,←MulAut.mul_apply,←map_mul,k,map_mul,MulAut.mul_apply,D.at_one,h,mul_comm]

end LocalData

end QIso.Supplement.SimplyLaced
