import Supplement.RootCone.Pairs

/-!
# The top group is central in the positive subgroup

The three transverse coordinates also bound height in grades
zero and one. Above those two grades the only root is the
highest root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V

theorem at_most_two {n : ℤ} (e : n^2 ≤ 4) : n ≤ 2 := by
  by_contra m
  have k : 3 ≤ n := by omega
  nlinarith

theorem ceiling {x : V} (a : x.pos) : x.ht ≤ highest.ht := by
  have hh : highest.ht = 11 := rfl
  have h := x.total
  by_cases k : 1 < x.a
  · rw [high_unique a.1 k]
  by_cases e : x.a = 1
  · obtain ⟨l,m,r⟩ := Layer.one ⟨a,e⟩
    have := small l
    have := small m
    have := small r
    omega
  have l := estimate a.1
  have := sq_nonneg x.a
  have := sq_nonneg x.u
  have := sq_nonneg x.v
  have := sq_nonneg x.w
  have b := at_most_two (n := x.u) (by omega)
  have c := at_most_two (n := x.v) (by omega)
  have d := at_most_two (n := x.w) (by omega)
  omega

end V

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P)

abbrev center := T.U V.highest

theorem central {x : V} (a : x.pos) : ⁅T.center,T.U x⁆ = ⊥ := by
  apply eq_bot_iff.mpr
  apply (T.upper ⟨_,V.highest_pos⟩ ⟨x,a⟩).trans
  apply iSup₂_le
  intro z k
  have h := V.ceiling z.property
  have t : V.highest.ht.toNat < z.val.ht.toNat := k.1
  omega

theorem axes_silent {i : Node} (e : V.s i V.highest = V.highest) :
    ⁅T.center,(P.axis i).pos⁆ = ⊥ ∧ ⁅T.center,(P.axis i).negRoot⁆ = ⊥ := by
  have a : move (P.axis i).s T.center = T.center := (T.action i _ V.highest_pos.1).trans
    (congrArg T.U e)
  have b : ⁅T.center,(P.axis i).pos⁆ = ⊥ := by
    rw [show (P.axis i).pos = T.U (V.e i) from (T.pos i).symm]
    exact T.central (V.simple i)
  have c := congrArg (move (P.axis i).s) b
  have d : move (P.axis i).s (P.axis i).pos = (P.axis i).negRoot := (P.axis i).swapped
  rw [StringLaw.conjugate,a,d,show move (P.axis i).s ⊥ = ⊥ by
    rw [move,Subgroup.smul_bot]] at c
  exact ⟨b,c⟩

theorem turn_center {i : Node} (e : V.s i V.highest = V.highest)
    (a : (At F K i)ˣ) {g : G} (m : g ∈ T.center) :
    Commute (Pin.turn (P.axis i) a) g := by
  obtain ⟨b,c⟩ := T.axes_silent e
  have k := StringLaw.quiet b m ((P.axis i).X_mem a)
  have j := StringLaw.quiet c m ((P.axis i).Y_mem (-(↑(a⁻¹) : At F K i)))
  rw [Pin.word]
  exact ((k.mul_right j).mul_right k).symm

theorem simple_center {i : Node} (e : V.s i V.highest = V.highest)
    {g : G} (m : g ∈ T.center) : Commute (P.axis i).s g :=
  Pin.turn_one (P.axis i) ▸ T.turn_center e 1 m

theorem scale_center {i : Node} (e : V.s i V.highest = V.highest)
    (a : (At F K i)ˣ) {g : G} (m : g ∈ T.center) :
    Commute ((P.axis i).scale a) g := by
  have t := (T.turn_center e a m).mul_left (T.simple_center e m).inv_left
  rwa [Pin.turn,mul_inv_cancel_right] at t

end Data

end QIso.Supplement.TwoLengths
