import Supplement.Pinning.Turn
import Supplement.Split.Bracket
import Supplement.Lattice.Leaves

/-!
# A reflection on a two-root string equals a commutator

Conjugation by the rank-one word produces a factor in each
root subgroup. Its centralizer forces the factor at the original
root to vanish. No signs or field identifications are prescribed.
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

theorem X_here (i : I) (t : K) : (D.R i).X t ∈ D.A (simple i) := by
  rw [D.pos]; exact (D.R i).X_mem _

theorem Y_here (i : I) (t : K) : (D.R i).Y t ∈ D.A (-simple i) := by
  rw [D.neg]; exact (D.R i).Y_mem _

variable [Fintype I] {i : I} {y : Vector I} {g : G}

theorem string (a : Kˣ) (r : P.Root y) (k : P.B (simple i) y = -1) (b : g ∈ D.A y) :
    MulAut.conj (Pin.turn (D.R i) a) g = ⁅(D.R i).X a,g⁆ := by
  have x := D.X_here i (↑a)
  have w := D.Y_here i (-(↑(a⁻¹) : K))
  have z := P.add_root (P.root i) r k
  have d := D.upper _ _ (P.root i) r k (commutator_mem_commutator x b)
  have f : P.B (simple i) (simple i + y) = 1 := by rw [map_add,P.base,k]; decide
  have j : P.B (-simple i) (simple i + y) = -1 := by rw [map_neg P.B,
    AddMonoidHom.neg_apply,f]
  have q := D.upper _ _ (P.neg (P.root i)) z j (commutator_mem_commutator w d)
  rw [neg_add_cancel_left] at q
  have h := D.commute _ _ (P.neg (P.root i)) r
    (by rw [map_neg P.B,AddMonoidHom.neg_apply,k]; decide) _ w _ b
  have c := D.commute _ _ z r (by
    rw [map_add P.B,AddMonoidHom.add_apply,k,show P.B y y = 2 from r]; decide) _ d _ b
  have l := D.commute _ _ (P.root i) z (by rw [f]; decide) _ x _ d
  have e := Pin.component (D.R i) a h c
  have s := (Pin.switched (D.R i) a h).mul_right l.inv_right
  rw [e,mul_inv_cancel_right] at s
  have n : (D.R i).X a ≠ 1 := fun m => a.ne_zero ((D.R i).inj (m.trans (D.R i).zero.symm))
  rw [e,D.detects (P.root i) r k x n ((D.A y).mul_mem q b) s,one_mul]

variable [Finite K]

theorem turn_on (a : Kˣ) (r : P.Root y) (k : P.B (simple i) y = -1) :
    move (Pin.turn (D.R i) a) (D.A y) = D.A (simple i + y) := by
  have x := D.X_here i (↑a)
  apply le_antisymm
  · rintro _ ⟨g,b,rfl⟩
    change MulAut.conj _ g ∈ _
    rw [D.string a r k b]
    exact D.upper _ _ (P.root i) r k (commutator_mem_commutator x b)
  intro z h
  have n : (D.R i).X a ≠ 1 := fun t => a.ne_zero ((D.R i).inj (t.trans (D.R i).zero.symm))
  obtain ⟨g,b,e⟩ := D.onto (P.root i) r k x n z h
  exact ⟨g,b,(D.string a r k b).trans e⟩

theorem string_stable (a : Kˣ) (r : P.Root y) (k : P.B (simple i) y = -1) :
    move ((D.R i).scale a) (D.A y) = D.A y ∧
    move ((D.R i).scale a) (D.A (simple i + y)) = D.A (simple i + y) := by
  have b := D.turn_on 1 r k
  rw [Pin.turn_one] at b
  constructor
  · have e := D.turn_on a⁻¹ r k
    rw [Pin.reverse,inv_inv,move_mul,←b] at e
    have w := congrArg (move (D.R i).s⁻¹) e
    rwa [move_inv,move_inv] at w
  have e := D.turn_on a r k
  rwa [Pin.turn,move_mul,b] at e

theorem neighbors {j : I} (e : P.Edge i j) (a : Kˣ) :
    move ((D.R i).scale a) (D.R j).pos = (D.R j).pos ∧
    move ((D.R i).scale a) (D.R j).negRoot = (D.R j).negRoot := by
  have b := (D.string_stable a (P.root j) e).1
  have p := P.neg (P.add_root (P.root i) (P.root j) e)
  have m : P.B (simple i) (-(simple i + simple j)) = -1 := by
    rw [map_neg,map_add,P.base,show P.B (simple i) (simple j) = -1 from e]; decide
  have t := (D.string_stable a p m).2
  rw [neg_add,←add_assoc,add_neg_cancel,zero_add,D.neg] at t
  rw [D.pos] at b
  exact ⟨b,t⟩

end LocalData

end QIso.Supplement.SimplyLaced
