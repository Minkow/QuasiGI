import Supplement.ShortPairs.Positions
import Supplement.ShortPairs.Entry

/-!
# Three simultaneous polarizations

The conjugating words preserve the highest group pointwise.
Hence the central parameter for each polarization agrees
with the one from the four long pairs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open ShortPair
open Multiplicative
open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data.Family
variable {P : Frame F K G} {T : Data P} (r : T.Family) {n : K → F}
  (c : Coefficient P n) [Finite G] [IsSimpleGroup G] [Finite F] [Finite K]
  (p : ℕ) [CharP F p] [CharP K p]

def low (P : Frame F K G) (i : Slot) (x : K) : G :=
  MulAut.conj (RootSystem.word P (word i)) ((direction P).X x)

def high (n : K → F) (i : Slot) (x : K) : G :=
  MulAut.conj (RootSystem.word P (word i)) (r.part n x)

omit [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] in
theorem low_mem (T : Data P) (i : Slot) (x : K) : low P i x ∈ T.U (ShortPair.left i) :=
  (T.transport (word i) V.minus_layer.pos.1).le
    (move_intro _ (T.direction_pos.le ((direction P).X_mem x)))

include c p

theorem high_mem (i : Slot) (x : K) : r.high n i x ∈ T.U (ShortPair.right i) :=
  (T.transport (word i) V.plus_layer.pos.1).le (move_intro _ (r.part_mem c p x))

theorem diagonal (i : Slot) (x y : K) :
    ⁅low P i x,r.high n i y⁆ = r.line (ofAdd (n (x+y) - n y - n x)) := by
  rw [low,high,←map_commutatorElement,r.cross c p]
  exact T.silent (allowed i) (r.mem _)

theorem separate_long {x y : V} (a : x.Layer) (b : y.Layer) (i : x.norm = 2)
    (j : y.norm = 1) {u v : G} (m : u ∈ T.U x) (k : v ∈ T.U y) : Commute u v :=
  StringLaw.quiet (T.off c.weights p a b (V.unlike a b i j)) m k

end Data.Family

end QIso.Supplement.TwoLengths
