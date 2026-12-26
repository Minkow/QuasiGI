import Supplement.FullDegree.Translations
import Supplement.Recognition.Opposite
import Supplement.Index.PolarDegree

/-!
# Coordinates at an isotropic point

The open chart has the normalized representative z + v + a u.
There can be several values of a. On the boundary the representative
is z + a u and its singularity is exactly the residual condition.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AffinePolar
open Module Submodule Recognition Isometry
open Polar hiding step
universe v u
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {O : Model K V} {D : Model K W} {x y z : V} {a b c : K}

open FullDegree
variable (P : Pair O)
local notation "R" => P.part.rest

def edge (r : R) (a : K) := r.val + a • P.u

theorem left_zero (z : R) : O.B z.val P.u = 0 := O.B.flip_zero (left P _)
theorem right_zero (z : R) : O.B z.val P.v = 0 := O.B.flip_zero (right P _)

theorem decomposition (x : V) :
    (P.read x).1 • P.u + (P.read x).2 • P.v + (P.project x).val = x := by
  have h := P.recover x
  rw [P.part.apply] at h
  exact h

theorem boundary (h : O.B P.u x = 0) : edge P (P.project x) (O.B P.v x) = x := by
  have a := P.focus x h
  rw [P.part.apply] at a
  change O.B P.v x • P.u + (0:K) • P.v + (P.project x).val = x at a
  rw [zero_smul,add_zero,add_comm] at a
  exact a

theorem edge_perp (r : R) (a : K) : O.B P.u (edge P r a) = 0 := by
  rw [edge,O.B.add,O.B.scale,left,P.uu,mul_zero,zero_add]

theorem edge_read (r : R) (a : K) : O.B P.v (edge P r a) = a := by
  rw [edge,O.B.add,O.B.scale,right,P.vu,mul_one,zero_add]

theorem edge_singular {r : R} (s : Singular P.residual r) (a : K) :
    Singular O (edge P r a) :=
  (show Singular O r.val from s).add ((singular_u P).scale _)
    (by rw [O.B.scale,left_zero,mul_zero])

theorem edge_nz {r : R} (n : r ≠ 0) (a : K) : edge P r a ≠ 0 := by
  intro h
  have t := edge_read P r a
  rw [h,O.B.zero_right] at t
  rw [edge,←t,zero_smul,add_zero] at h
  exact n (Subtype.ext h)

theorem exists_chart (z : R) : ∃ a, Singular O (chart P z.val a) :=
  chart_exists P (left_zero P _) (right_zero P _)

theorem chart_ne (z : R) (a : K) : chart P z.val a ≠ 0 := by
  intro e
  have h := chart_unit P (left_zero P z) a
  rw [e,O.B.zero_left] at h
  exact zero_ne_one h

theorem normalized (h : O.B x P.u = 1) : ∃ z : R, ∃ a : K, chart P z.val a = x := by
  obtain ⟨z,a,e⟩ := chart_decompose P h
  refine ⟨⟨z.val,?_⟩,a,e⟩
  apply (P.part.orth _).mpr
  intro y
  change O.B (y.1 • P.u + y.2 • P.v) z.val = 0
  rw [O.B.add_left,O.B.scale_left,O.B.scale_left,O.B.flip_zero (rest_u P z),
    O.B.flip_zero (rest_v P z),mul_zero,mul_zero,zero_add]

theorem incidence (z r : R) (a b : K) :
    O.B (chart P z.val a) (edge P r b) = P.residual.B z r + b := by
  rw [edge,O.B.add,O.B.scale,chart_unit P (left_zero P z),mul_one,chart,
    O.B.add_left,O.B.add_left,O.B.scale_left,left,right,mul_zero,add_zero,add_zero]
  rfl

theorem spans [Finite K] [Finite V] (O : Model K V) (hi : 3 ≤ finrank K V) (v : V) :
    ∃ x y z, Singular O x ∧ Singular O y ∧ Singular O z ∧ v = x - (y+z) := by
  obtain ⟨Q⟩ := PolarIndex.pair O hi
  obtain ⟨a,h⟩ := exists_chart Q (Q.project v)
  refine ⟨_,_,_,h,(singular_u Q).scale (a-(Q.read v).1),
    (show Singular O Q.v from ⟨Q.vv,Q.qv⟩).scale (1-(Q.read v).2),?_⟩
  apply (decomposition Q v).symm.trans
  rw [chart,sub_smul,sub_smul,one_smul]
  abel

end QIso.Supplement.AffinePolar
