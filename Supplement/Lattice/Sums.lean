import Supplement.Lattice.Form

/-!
# Recovering roots from nonnegative integral combinations

A root written as a sum of roots can be recovered by successively
adding pairs of inner product minus one, possibly discarding some
summands. This argument uses only positive definiteness and integrality.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Form
variable (P : Form I)

variable {S : Set (Vector I)} {x y : Vector I}

private theorem pos_term {l : List (Vector I)} (hx : P.Root x) (h : l.sum = x) :
    ∃ y ∈ l, 0 < P.B x y := by
  by_contra! t
  have k : P.B x l.sum ≤ 0 := by
    clear h
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.sum_cons,map_add]
      exact add_nonpos (t y List.mem_cons_self) (ih fun z hz => t z (List.mem_cons_of_mem _ hz))
  rw [h,show P.B x x = 2 from hx] at k
  omega

/-- Local addition suffices to recover any root in the additive monoid. -/
theorem sum_root (roots : ∀ x ∈ S, P.Root x)
    (step : ∀ x ∈ S, ∀ y ∈ S, P.B x y = -1 → x + y ∈ S)
    (l : List (Vector I)) (all : ∀ v ∈ l, v ∈ S)
    {x : Vector I} (hx : P.Root x) (h : l.sum = x) : x ∈ S := by
  obtain ⟨y,hy,g⟩ := P.pos_term hx h
  have b := all y hy
  by_cases e : x = y
  · exact e.symm ▸ b
  have c := roots y b
  have d := P.strict hx c e
  have m : P.B x y = 1 := by omega
  have k : (l.erase y).sum = x-y := by
    have a := (List.perm_cons_erase hy).sum_eq
    rw [List.sum_cons,add_comm,h] at a
    exact eq_sub_iff_add_eq.mpr a.symm
  have w : (l.erase y).length < l.length := by
    rw [List.length_erase_of_mem hy]
    have := List.length_pos_of_mem hy
    omega
  have p := sum_root roots step (l.erase y)
    (fun v hv => all v (List.erase_subset hv)) (P.subtract hx c m) k
  have o : P.B (x-y) y = -1 := by
    rw [map_sub P.B,AddMonoidHom.sub_apply,m,show P.B y y = 2 from c]
    decide
  simpa only [sub_add_cancel] using step _ p y b o
termination_by l.length

theorem add_root (hx : P.Root x) (hy : P.Root y) (h : P.B x y = -1) : P.Root (x+y) := by
  have e : P.B x (-y) = 1 := by rw [map_neg,h]; decide
  simpa using P.subtract hx (P.neg hy) e

end Form

end QIso.Supplement.SimplyLaced
