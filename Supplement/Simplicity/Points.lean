import Supplement.Simplicity.Transport
import Supplement.Realization.Spanning

/-!
# The two relations on singular lines

Both the orthogonality graph on distinct lines and its complement
have diameter at most two. Fixing every line forces a scalar.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Simplicity
open Module Submodule Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {g h : V ≃ₗ[K] V}

open Realization
abbrev group (O : Model K V) := Recognition.Derived O

def identity (O : Model K V) : Cover (group O) (group O) where
  π := MonoidHom.id _
  onto := Function.surjective_id
  scalar f e := by
    change f = 1 at e
    subst f
    exact ⟨1,fun x => (one_smul K x).symm⟩

abbrev action (O : Model K V) := polarAction (identity O)

variable [Finite K] [Finite V] (hi : 9 ≤ finrank K V)
include hi

theorem central {a : group O} (h : ∀ X, action O a X = X) : a ∈ Subgroup.center (group O) := by
  have m (z : V) (n : Vertex (Realization.polar O hi) z) : ∃ t : K, a.val z = t • z := by
    let X : PolarPoint O := Point.ofVec K n.2 (show Singular O z from n.1)
    have e : a.val z ∈ (action O a X).line :=
      (identity O).act_mem (polar_admits O) a (mem_span_singleton_self _)
    rw [h] at e
    obtain ⟨c,k⟩ := mem_span_singleton.mp (show a.val z ∈ (K ∙ z : Submodule K V) from e)
    exact ⟨c,k.symm⟩
  obtain ⟨c,t⟩ := uniform (Realization.polar O hi) id a.val (fun _ n => n.2)
    (fun _ _ p => p.apart) (fun _ _ _ => rfl) (fun _ _ _ => map_add _ _ _) m
  have eq (y : V) : a.val y = c • y :=
    (polar_spans O hi).eq (F := a.val.toLinearMap.toAddMonoidHom)
      (H := c • AddMonoidHom.id V) t y
  apply Subgroup.mem_center_iff.mpr
  intro k
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  change k.val (a.val y) = a.val (k.val y)
  rw [eq,eq,map_smul]

theorem common_orthogonal (X Y : PolarPoint O) :
    ∃ Z : PolarPoint O, X ≠ Z ∧ Y ≠ Z ∧ Orth X Z ∧ Orth Y Z := by
  obtain ⟨z,h⟩ := extend_singular hi O (plane K X.vec Y.vec)
    ((plane_size K _ _).trans (by decide))
  let Z : PolarPoint O := Point.ofVec K h.nz h.good
  have m : z ∈ Z.line := Point.ofVec_mem K h.nz h.good
  have e : X ≠ Z := by
    intro t
    rw [←t,X.span_eq] at m
    exact h.out (Submodule.mem_sup_left m)
  have f : Y ≠ Z := by
    intro t
    rw [←t,Y.span_eq] at m
    exact h.out (Submodule.mem_sup_right m)
  exact ⟨Z,e,f,(orth_rep X.nz h.nz X.mem m).mpr (O.B.flip_zero (h.orth _
      (Submodule.mem_sup_left (mem_span_singleton_self _)))),
    (orth_rep Y.nz h.nz Y.mem m).mpr (O.B.flip_zero (h.orth _
      (Submodule.mem_sup_right (mem_span_singleton_self _))))⟩

theorem common_opposite {X Y : PolarPoint O} (n : X ≠ Y) :
    ∃ Z : PolarPoint O, ¬ Orth X Z ∧ ¬ Orth Y Z := by
  have a : X.vec ∉ (K ∙ (0 : V) : Submodule K V) := by
    rw [span_zero_singleton,Submodule.mem_bot]; exact X.nz
  have b : Y.vec ∉ plane K (0 : V) X.vec := by
    have k := Point.distinct n.symm
    rw [X.span_eq] at k
    rwa [plane,span_zero_singleton,bot_sup_eq]
  obtain ⟨z,s,p,q,_⟩ := pivot hi a b O
  have nz : z ≠ 0 := fun e => zero_ne_one ((O.B.zero_left _).symm.trans (e ▸ p))
  let Z : PolarPoint O := Point.ofVec K nz s
  have m : z ∈ Z.line := Point.ofVec_mem K nz s
  exact ⟨Z,fun r => one_ne_zero (p.symm.trans ((orth_rep nz X.nz m X.mem).mp r.flip)),
    fun r => one_ne_zero (q.symm.trans ((orth_rep nz Y.nz m Y.mem).mp r.flip))⟩

end QIso.Supplement.Simplicity
