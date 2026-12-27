import Supplement.EightRoots.Trim

/-!
# Subintervals within a positive gallery

Indices in a band run from the first endpoint up to but
excluding the second. Peeling the first reflection reduces
arbitrary bands to the interval axiom at a simple root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F}

namespace Link
variable (P : Link S G)

def band (i : Bool) (a b : ℕ) : Subgroup G :=
  ⨆ j, ⨆ (_ : a ≤ j), ⨆ (_ : j < b), P.root i j

theorem in_band {i : Bool} {a b j : ℕ} (l : a ≤ j) (r : j < b) :
    P.root i j ≤ P.band i a b :=
  le_iSup_of_le j (le_iSup_of_le l (le_iSup_of_le r le_rfl))

theorem band_le {i : Bool} {a b : ℕ} {N : Subgroup G}
    (h : ∀ j, a ≤ j → j < b → P.root i j ≤ N) : P.band i a b ≤ N :=
  iSup_le fun j => iSup_le fun l => iSup_le (h j l)

theorem subband {i : Bool} {a b c d : ℕ} (l : c ≤ a) (r : b ≤ d) :
    P.band i a b ≤ P.band i c d :=
  P.band_le fun _ x y => P.in_band (l.trans x) (y.trans_le r)

theorem peel (i : Bool) (a b : ℕ) :
    P.band i (a+1) (b+1) = move (P.turn i) (P.band (!i) a b) := by
  apply le_antisymm
  · apply P.band_le
    rintro (_|j) h k
    · omega
    exact move_le _ (P.in_band (by omega : a ≤ j) (by omega))
  have t : P.band (!i) a b ≤ move (P.turn i) (P.band i (a+1) (b+1)) := by
    apply P.band_le
    intro j l r
    rw [←P.undo i j]
    exact move_le _ (P.in_band (by omega) (by omega))
  apply (move_le _ t).trans
  rw [←move_mul,P.square,move_one]

theorem band_step {i : Bool} {a b : ℕ} (h : a < b) :
    P.band i a b = P.root i a ⊔ P.band i (a+1) b := by
  apply le_antisymm
  · apply P.band_le
    intro j l r
    rcases l.eq_or_lt with e|q
    · rw [e]; exact le_sup_left
    exact (P.in_band q r).trans le_sup_right
  exact sup_le (P.in_band le_rfl h) (P.subband (by omega) le_rfl)

theorem band_empty (i : Bool) (a : ℕ) : P.band i a a = ⊥ :=
  eq_bot_iff.mpr (P.band_le fun _ l r => (not_lt_of_ge l r).elim)

theorem singleton (i : Bool) (a : ℕ) : P.band i a (a+1) = P.root i a := by
  rw [P.band_step (by omega),P.band_empty,sup_bot_eq]

end Link

end QIso.Supplement.Octagon
