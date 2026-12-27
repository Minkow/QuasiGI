import Supplement.RootCone.Pairs
import Supplement.RootCone.Center

/-!
# The plane spanned by the last transverse direction and the grade

The two short roots in this plane have heights five and six.
Height and two separating functionals bound the possible terms
in a commutator with the adjacent long root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
namespace V

def shortMinus : V := ⟨1,1,2,1⟩
def shortPlus : V := ⟨1,2,2,1⟩

theorem minus_layer : shortMinus.Layer := by
  constructor
  · norm_num [pos,root,long,short,shortMinus,positive,norm]
  rfl

theorem plus_layer : shortPlus.Layer := by
  constructor
  · norm_num [pos,root,long,short,shortPlus,positive,norm]
  rfl

variable {x y z : V}

theorem Between.axis (h : Between x y z) (i : x.u = 0) (j : x.v = 0)
    (k : y.u = 0) (l : y.v = 0) : z.u = 0 ∧ z.v = 0 := by
  have t (a b : ℤ) : 0 ≤ a*z.u+b*z.v := by
    have p := h (measure 0 a b 0) (by simp [read,i,j]) (by simp [read,k,l])
    simpa [read] using p
  have a := t 1 0
  have b := t (-1) 0
  have c := t 0 1
  have d := t 0 (-1)
  omega

theorem axis_top (m : z.pos) (t : 5 < z.ht) (b : z.u = 0 ∧ z.v = 0) :
    z = shortPlus ∨ z = highest := by
  by_cases h : 1 < z.a
  · exact Or.inr (high_unique m.1 h)
  have d := z.total
  have e := estimate m.1
  rw [b.1,b.2] at d e
  have l : z.w ≤ 2 := by nlinarith only [e,sq_nonneg z.a]
  have a : z.a = 1 := by omega
  have w := small (n := z.w) (by rw [a] at e; omega)
  exact Or.inl (determine a b.1 b.2 (show z.w = 1 by omega))

theorem axis_end (m : z.pos) (t : shortPlus.ht < z.ht) (r : Between (e B) shortPlus z) :
    False := by
  change 6 < z.ht at t
  rcases axis_top m (by omega) (r.axis rfl rfl rfl rfl) with k|k
  · rw [k] at t
    exact lt_irrefl _ t
  subst z
  have n := r (measure (-1) 0 0 1) (by decide) (by decide)
  rw [read_top] at n
  norm_num at n

end V

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include h p

theorem short_terms :
    ⁅T.U V.shortMinus,T.U (V.e B)⁆ ≤ T.U V.shortPlus ⊔ T.center := by
  apply T.bracket h p V.minus_layer.pos (V.simple B)
  intro z k t _ r
  rcases V.axis_top k t (r.axis rfl rfl rfl rfl) with e|e
  · rw [e]; exact le_sup_left
  rw [e]; exact le_sup_right

theorem short_end : ⁅T.U (V.e B),T.U V.shortPlus⁆ = ⊥ := by
  apply eq_bot_iff.mpr
  apply T.bracket h p (V.simple B) V.plus_layer.pos
  exact fun _ k _ t r => (V.axis_end k t r).elim

end Data

end QIso.Supplement.TwoLengths
