import Supplement.Simplicity.Transport
import Supplement.AffinePolar.Action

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

abbrev group (O : Model K V) := Recognition.Derived O

def identity (O : Model K V) : Cover (group O) (group O) where
  π := MonoidHom.id _
  onto := Function.surjective_id
  scalar f e := by
    change f = 1 at e
    subst f
    exact ⟨1,fun x => (one_smul K x).symm⟩

abbrev action (O : Model K V) := polarAction (identity O)

variable [Finite K] [Finite V]

theorem central (hi : 5 ≤ finrank K V) {a : group O} (h : ∀ X, action O a X = X) : a ∈ Subgroup.center (group O) := by
  have c : a.val ∈ Subgroup.center (V ≃ₗ[K] V) := by
    apply AffinePolar.central (by omega) (inside O a.property)
    intro z n s
    let X : PolarPoint O := Point.ofVec K n s
    have e : a.val z ∈ (action O a X).line :=
      (identity O).act_mem (polar_admits O) a (mem_span_singleton_self _)
    rw [h] at e
    obtain ⟨c,k⟩ := mem_span_singleton.mp (show a.val z ∈ (K ∙ z : Submodule K V) from e)
    exact ⟨c,fun t => (a.val.map_ne_zero_iff.mpr n) (by rw [←k,t,zero_smul]),k.symm⟩
  exact Subgroup.mem_center_iff.mpr fun k => Subtype.ext (Subgroup.mem_center_iff.mp c k.val)

variable (hi : PolarRange O)
include hi

theorem common_orthogonal {X Y : PolarPoint O} (n : X ≠ Y) :
    ∃ Z : PolarPoint O, X ≠ Z ∧ Y ≠ Z ∧ Orth X Z ∧ Orth Y Z := by
  by_cases e : Orth X Y
  · obtain ⟨T,p,q,h⟩ := third n e
    exact ⟨T,p.symm,q.symm,join_closed h (orth_self X) e,join_closed h e.flip (orth_self Y)⟩
  have a : O.B Y.vec X.vec ≠ 0 := fun t => e (Orth.flip t)
  let c := (O.B Y.vec X.vec)⁻¹
  let P : Pair O := ⟨c • X.vec,Y.vec,(X.good.scale c).1,Y.good.1,
    by rw [O.B.scale,inv_mul_cancel₀ a],(X.good.scale c).2,Y.good.2⟩
  obtain ⟨Q⟩ := hi.complement P
  have s : Singular O Q.u.val := ⟨Q.uu,Q.qu⟩
  have k : Q.u.val ≠ 0 := fun w => FullDegree.nz_u Q (Subtype.ext w)
  let Z : PolarPoint O := Point.ofVec K k s
  have m : Q.u.val ∈ Z.line := Point.ofVec_mem K k s
  have b : O.B X.vec Q.u.val = 0 := by
    have l : O.B (c • X.vec) Q.u.val = 0 := FullDegree.left P Q.u
    rw [O.B.scale_left] at l
    exact (mul_eq_zero.mp l).resolve_left ((map_ne_zero _).mpr (inv_ne_zero a))
  have i : Orth X Z := (orth_rep X.nz k X.mem m).mpr b
  have j : Orth Y Z := (orth_rep Y.nz k Y.mem m).mpr (FullDegree.right P Q.u)
  exact ⟨Z,fun p => e (p.symm ▸ j.flip),fun p => e (p.symm ▸ i),i,j⟩

theorem common_opposite {X Y : PolarPoint O} (n : X ≠ Y) :
    ∃ Z : PolarPoint O, ¬ Orth X Z ∧ ¬ Orth Y Z := by
  have a : X.vec ∉ (K ∙ (0 : V) : Submodule K V) := by
    rw [span_zero_singleton,Submodule.mem_bot]; exact X.nz
  have b : Y.vec ∉ plane K (0 : V) X.vec := by
    have k := Point.distinct n.symm
    rw [X.span_eq] at k
    rwa [plane,span_zero_singleton,bot_sup_eq]
  obtain ⟨z,s,p,q,_⟩ := pivot (fun t => by rw [span_zero_singleton,bot_sup_eq]; exact hi.spare t) a b
  have nz : z ≠ 0 := fun e => zero_ne_one ((O.B.zero_left _).symm.trans (e ▸ p))
  let Z : PolarPoint O := Point.ofVec K nz s
  have m : z ∈ Z.line := Point.ofVec_mem K nz s
  exact ⟨Z,fun r => one_ne_zero (p.symm.trans ((orth_rep nz X.nz m X.mem).mp r.flip)),
    fun r => one_ne_zero (q.symm.trans ((orth_rep nz Y.nz m Y.mem).mp r.flip))⟩

end QIso.Supplement.Simplicity
