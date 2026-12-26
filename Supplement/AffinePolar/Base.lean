import Supplement.AffinePolar.Relation

/-!
# Choosing the images of a hyperbolic pair

Normalize opposite representatives by their pairing with the first
endpoint. The perpendicular space of the pair is intrinsic.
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

structure Based (e : PolarPoint O ≃ PolarPoint D) (P : Pair O) (Q : Pair D) : Prop where
  col : Collineation e
  fst : Link e P.u Q.u
  snd : Link e P.v Q.v

variable {e : PolarPoint O ≃ PolarPoint D} {P : Pair O} {Q : Pair D}
  {v z : P.part.rest} {w t : Q.part.rest}

open FullDegree

theorem Based.symm (h : Based e P Q) : Based e.symm Q P :=
  ⟨h.col.symm,h.fst.symm,h.snd.symm⟩

theorem choose_base (t : Collineation e) (P : Pair O) : ∃ Q, Based e P Q := by
  obtain ⟨u,k⟩ := lift e (pair_nz P).1 ⟨P.uu,P.qu⟩
  obtain ⟨v,l⟩ := lift e (pair_nz P).2 ⟨P.vv,P.qv⟩
  have n : D.B v u ≠ 0 := fun a => one_ne_zero (P.vu.symm.trans ((l.orth k t).mpr a))
  have p := k.right (inv_ne_zero n)
  exact ⟨⟨_,_,p.target.1,l.target.1,by rw [D.B.scale,inv_mul_cancel₀ n],
    p.target.2,l.target.2⟩,t,p,l⟩

theorem Based.residue (h : Based e P Q) (n : v ≠ 0) (a : Singular P.residual v) :
    ∃ w : Q.part.rest, Link e v.val w.val := by
  obtain ⟨u,r⟩ := lift e (x := v.val) (fun b => n (Subtype.ext b)) a
  have i := (h.fst.orth r h.col).mp (left P v)
  have j := (h.snd.orth r h.col).mp (right P v)
  refine ⟨⟨u,(Q.part.orth _).mpr ?_⟩,r⟩
  intro y
  change D.B (y.1 • Q.u + y.2 • Q.v) u = 0
  rw [D.B.add_left,D.B.scale_left,D.B.scale_left,i,j,mul_zero,mul_zero,zero_add]

theorem Based.chart (h : Based e P Q) (p : Singular O (chart P z.val a)) :
    ∃ w : Q.part.rest, ∃ b, Link e (chart P z.val a) (chart Q w.val b) := by
  obtain ⟨y,l⟩ := lift e (chart_ne P z a) p
  have n : D.B y Q.u ≠ 0 := fun b =>
    one_ne_zero ((chart_unit P (left_zero P z) a).symm.trans ((l.orth h.fst h.col).mpr b))
  let c := D.B.σ.symm (D.B y Q.u)⁻¹
  have i : D.B.σ c = (D.B y Q.u)⁻¹ := D.B.σ.apply_symm_apply _
  have u : c ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero n)
  obtain ⟨w,b,d⟩ := normalized Q (x := c • y)
    (by rw [D.B.scale_left,i,inv_mul_cancel₀ n])
  exact ⟨w,b,d.symm ▸ l.right u⟩

theorem edge_not {r : P.part.rest} (n : r ≠ 0) (a : K) :
    edge P r a ∉ (K ∙ P.u : Submodule K V) := by
  intro m
  obtain ⟨b,h⟩ := mem_span_singleton.mp m
  have l := edge_read P r a
  rw [←h,O.B.scale,P.vu,mul_one] at l
  have k : r.val + a • P.u = 0 + a • P.u := by rw [zero_add]; rw [l] at h; exact h.symm
  exact n (Subtype.ext (add_right_cancel k))

end QIso.Supplement.AffinePolar
