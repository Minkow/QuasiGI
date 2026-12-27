import Supplement.RootCone.Orient
import Supplement.RootSystem.Halfspaces
import Supplement.TwoLengths.Slice

/-!
# A support restriction for positive commutators

Every integral functional nonnegative on the two input
roots must be nonnegative on a surviving output root.
Perturb by height to handle the boundary.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V

def Between (x y z : V) : Prop :=
  ∀ f : V, 0 ≤ f.eval x → 0 ≤ f.eval y → 0 ≤ f.eval z

def adjust (f : V) (n : ℤ) : V :=
  ⟨n*f.a+1,n*f.b+1,n*f.c+1,n*f.d+1⟩

theorem adjusted (f : V) (n : ℤ) (x : V) :
    (f.adjust n).eval x = n * f.eval x + x.ht := by
  simp only [adjust,eval,ht]
  ring

theorem weak {x y z : V} (a : x.pos) (b : y.pos) (c : z.pos)
    (k : ∀ f : V, 0 < f.eval x → 0 < f.eval y → 0 ≤ f.eval z) : Between x y z := by
  intro f m n
  have j := height_positive c
  have p := k (f.adjust (z.ht+1))
    (by rw [adjusted]; exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) m) (height_positive a))
    (by rw [adjusted]; exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) n) (height_positive b))
  rw [adjusted] at p
  by_contra l
  have e := mul_le_mul_of_nonneg_left (show f.eval z ≤ -1 by omega) (show 0 ≤ z.ht+1 by omega)
  linarith only [p,e]

end V

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include p

theorem constrain {x y z : Positive}
    (r : T.U z.val ≤ (T.chart h).hull ⁅T.U x.val,T.U y.val⁆) :
    V.Between x.val y.val z.val := by
  apply V.weak x.property y.property z.property
  intro f a b
  obtain ⟨l,e⟩ := T.orient h f
  have u := (T.chart h).product (T.disjoint h p) (T.negative h) l r
    (e _ (Or.inl x.property) a) (e _ (Or.inl y.property) b)
  by_contra n
  have t : V.Signed (-z.val) := V.Signed.negative (Or.inl z.property)
  have v := e _ t (by rw [V.eval_neg]; omega)
  let w := RootSystem.word P l
  have q : IsPGroup p (move w⁻¹ (T.chart h).U) :=
    ((T.chart h).primary p).map (MulAut.conj w⁻¹).toMonoidHom
  exact (T.chart h).separate p z q (RootSystem.Chart.pull_le.mpr u)
    (RootSystem.Chart.pull_le.mpr v)

end Data

end QIso.Supplement.TwoLengths
