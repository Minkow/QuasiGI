import Supplement.ShortPairs.Sides

/-!
# Seven pairs on one central line

Use the length obstruction for every mixed bracket.
Within the short family, matching the index is necessary
for any nonzero bracket.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open ShortPair PairedForms
open Multiplicative
open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data.Family
variable {P : Frame F K G} {T : Data P} (r : T.Family) {n : K → F}
  (c : Coefficient P n) [Finite G] [IsSimpleGroup G] [Finite F] [Finite K]
  (p : ℕ) [CharP F p] [CharP K p]

def blocks : Blocks Slot K r.line where
  x := low P
  y := r.high n
  centralX i t u := (StringLaw.quiet (T.central (ShortPair.x i).pos) (r.mem u.toAdd) (low_mem T i t)).symm
  centralY i t u :=
    (StringLaw.quiet (T.central (ShortPair.y i).pos) (r.mem u.toAdd) (r.high_mem c p i t)).symm
  left i j t s := StringLaw.quiet (T.off c.weights p (ShortPair.x i) (ShortPair.x j) (ShortPair.away i j))
    (low_mem T i t) (low_mem T j s)
  right i j t s := StringLaw.quiet (T.off c.weights p (ShortPair.y i) (ShortPair.y j) (ShortPair.apart i j))
    (r.high_mem c p i t) (r.high_mem c p j s)
  off i j e t s := StringLaw.quiet
    (T.off c.weights p (ShortPair.x i) (ShortPair.y j) (fun h => e (match_index h)))
    (low_mem T i t) (r.high_mem c p j s)

theorem apart_long : r.pairs.toBlocks.Apart (r.blocks c p) := by
  have l (i : LongPair.Index) : (LongPair.left i).norm = 2 :=
    (V.act_length (LongPair.word i) _).trans (show (V.e A).norm = 2 from rfl)
  have m (i : LongPair.Index) : (LongPair.right i).norm = 2 :=
    (V.act_length (LongPair.word i) _).trans (show V.mate.norm = 2 from rfl)
  have s (i : Slot) : (ShortPair.left i).norm = 1 :=
    (V.act_length (word i) _).trans (show V.shortMinus.norm = 1 from rfl)
  have t (i : Slot) : (ShortPair.right i).norm = 1 :=
    (V.act_length (word i) _).trans (show V.shortPlus.norm = 1 from rfl)
  exact ⟨fun i j u v => separate_long c p (LongPair.x i) (ShortPair.x j) (l i) (s j)
      (r.first i u) (low_mem T j v),
    fun i j u v => separate_long c p (LongPair.x i) (ShortPair.y j) (l i) (t j)
      (r.first i u) (r.high_mem c p j v),
    fun i j u v => separate_long c p (LongPair.y i) (ShortPair.x j) (m i) (s j)
      (r.second i u) (low_mem T j v),
    fun i j u v => separate_long c p (LongPair.y i) (ShortPair.y j) (m i) (t j)
      (r.second i u) (r.high_mem c p j v)⟩

end Data.Family

end QIso.Supplement.TwoLengths
