import Supplement.RootStrings.Positive
import Supplement.RootCoordinates.Weights

/-!
# Moving pairs of root groups without choosing signs

Successive groups commute by the open-interval law. A simple
reflection reverses the other five groups. Moving only subgroups
avoids any assumption about the choice of a sign on a root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

def CommuteSubgroups (H J : Subgroup G) := ∀ x ∈ H, ∀ y ∈ J, Commute x y

namespace CommuteSubgroups
variable {H J : Subgroup G}
theorem symm (h : CommuteSubgroups H J) : CommuteSubgroups J H :=
  fun x a y b => (h y b x a).symm

theorem turn (h : CommuteSubgroups H J) (s : G) :
    CommuteSubgroups (move s H) (move s J) := by
  rintro _ ⟨x,u,rfl⟩ _ ⟨y,v,rfl⟩
  exact (h x u y v).map (MulAut.conj s)

theorem ranges {X Y : Type v} {f : X → G} {g : Y → G}
    (a : Set.range f = ↑H) (b : Set.range g = ↑J) :
    CommuteSubgroups H J ↔ ∀ x y, Commute (f x) (g y) := by
  change (∀ x ∈ (↑H : Set G), ∀ y ∈ (↑J : Set G), Commute x y) ↔ _
  rw [←a,←b]
  simp

end CommuteSubgroups

namespace Relations
variable (R : Relations C)
include R

theorem consecutive_true {j : ℕ} (h : j+1 < 6) :
    CommuteSubgroups (C.root true j) (C.root true (j+1)) := by
  have k : C.between j (j+1) ≤ ⊥ :=
    iSup_le fun l => iSup_le fun a => by omega
  have m := (R.interval j (j+1) (Nat.lt_succ_self _) h).trans k
  intro x a y b
  exact commutatorElement_eq_one_iff_commute.mp (mem_bot.mp (commutator_le.mp m x a y b))

variable [Finite G]

theorem consecutive (i : Bool) {j : ℕ} (h : j+1 < 6) :
    CommuteSubgroups (C.root i j) (C.root i (j+1)) := by
  cases i
  · rw [R.reverse false (by omega : j < 6),R.reverse false h,Bool.not_false,
      show 5-j=5-(j+1)+1 by omega]
    exact (R.consecutive_true (by omega : 5-(j+1)+1 < 6)).symm
  exact R.consecutive_true h

theorem left_turn (i : Bool) {j : ℕ} (l : 0 < j) (h : j < 6) :
    move (C.turn i) (C.root i j) = C.root i (6-j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [R.undo,R.reverse (!i) (by omega : k < 6),Bool.not_not,show 5-k=6-(k+1) by omega]

theorem right_turn (i : Bool) {j : ℕ} (h : j < 5) :
    move (C.turn (!i)) (C.root i j) = C.root i (4-j) := by
  rw [R.reverse i (by omega : j < 6),R.left_turn (!i) (by omega) (by omega),
    R.reverse (!i) (by omega),Bool.not_not,show 5-(6-(5-j))=4-j by omega]

end Relations

end QIso.Supplement.Hexagon
