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

variable [Finite K] [Finite V] (hi : 7 ≤ finrank K V)
include hi

theorem central {a : group O} (h : ∀ X, action O a X = X) : a ∈ Subgroup.center (group O) := by
  have m (z : V) (s : Singular O z) : ∃ t : K, a.val z = t • z := by
    by_cases n : z = 0
    · exact ⟨0,by rw [n,map_zero,zero_smul]⟩
    let X : PolarPoint O := Point.ofVec K n s
    have e : a.val z ∈ (action O a X).line :=
      (identity O).act_mem (polar_admits O) a (mem_span_singleton_self _)
    rw [h] at e
    obtain ⟨c,k⟩ := mem_span_singleton.mp (show a.val z ∈ (K ∙ z : Submodule K V) from e)
    exact ⟨c,k.symm⟩
  have same {x z : V} {c d : K} (u : Singular O x) (v : Singular O z)
      (n : x ≠ 0) (p : Apart K x z) (k : O.B z x = 0)
      (b : a.val x = c • x) (e : a.val z = d • z) : c = d := by
    obtain ⟨f,t⟩ := m _ (u.add v (O.B.flip_zero k))
    rw [map_add,b,e,smul_add] at t
    exact (p.coeff n t).1.trans (p.coeff n t).2.symm
  obtain ⟨P,_,_⟩ := spare O ⊥ (by simp; omega)
  have nz : P.u ≠ 0 := fun e => one_ne_zero (P.vu.symm.trans (by rw [e,O.B.zero_right]))
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  obtain ⟨c,t⟩ := m _ s
  have ray (x : V) (u : Singular O x) : a.val x = c • x := by
    by_cases n : x = 0
    · rw [n,map_zero,smul_zero]
    obtain ⟨d,b⟩ := m _ u
    obtain ⟨Q,l,r⟩ := spare O (plane K x P.u) (by have := plane_size K x P.u; omega)
    have out : Q.u ∉ plane K x P.u := fun v => one_ne_zero (Q.vu.symm.trans (r _ v))
    have v : Singular O Q.u := ⟨Q.uu,Q.qu⟩
    obtain ⟨f,e⟩ := m _ v
    rw [b,same u v n (off_line out) (l _ (plane_L K _ _)) b e,
      same s v nz (off_second out) (l _ (plane_R K _ _)) t e]
  have eq (y : V) : a.val y = c • y := by
    obtain ⟨x,z,w,u,v,q,r⟩ := singular_span O (by omega) y
    rw [r,map_sub,map_add,ray _ u,ray _ v,ray _ q,smul_sub,smul_add]
  apply Subgroup.mem_center_iff.mpr
  intro k
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  change k.val (a.val y) = a.val (k.val y)
  rw [eq,eq,map_smul]

theorem common_orthogonal (X Y : PolarPoint O) :
    ∃ Z : PolarPoint O, X ≠ Z ∧ Y ≠ Z ∧ Orth X Z ∧ Orth Y Z := by
  obtain ⟨P,l,r⟩ := spare O (plane K X.vec Y.vec) (by have := plane_size K X.vec Y.vec; omega)
  let z := P.u
  have h : Extends O (plane K X.vec Y.vec) z :=
    ⟨fun v => one_ne_zero (P.vu.symm.trans (r _ v)),⟨P.uu,P.qu⟩,l⟩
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
  obtain ⟨z,s,p,q,_⟩ := pivot (room O (by have := size_line K (0 : V); omega)) a b
  have nz : z ≠ 0 := fun e => zero_ne_one ((O.B.zero_left _).symm.trans (e ▸ p))
  let Z : PolarPoint O := Point.ofVec K nz s
  have m : z ∈ Z.line := Point.ofVec_mem K nz s
  exact ⟨Z,fun r => one_ne_zero (p.symm.trans ((orth_rep nz X.nz m X.mem).mp r.flip)),
    fun r => one_ne_zero (q.symm.trans ((orth_rep nz Y.nz m Y.mem).mp r.flip))⟩

end QIso.Supplement.Simplicity
