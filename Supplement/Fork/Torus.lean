import Supplement.Fork.Cartan

/-!
# A diagonal element at the first edge

Both coroots use the same unit. The first simple root sees the
multiplier a. After rotation it sees the inverse multiplier.
This prescription works over the field of three elements too.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace Roots
variable (D : Roots P K G)

def t (i j : I) (a : Kˣ) : G := (D.R i).scale a * (D.R j).scale a

private theorem separation {l : List I} {i j k : I} (d : l.Nodup)
    (h : P.Step l i j) (g : P.Step l j k) : P.B (simple i) (simple k) = 0 := by
  obtain ⟨u,v,rfl,_,a,_⟩ := h
  obtain ⟨s,r,e,_⟩ := g
  have p : (u ++ [i]) ++ j :: v = s ++ j :: k :: r := by simpa using e
  have z : ((u ++ [i]) ++ j :: v).Nodup := by simpa using d
  rw [List.nodup_append] at z
  have b : j ∉ u ++ [i] := fun m => z.2.2 _ m _ List.mem_cons_self rfl
  have f := ((List.append_cons_inj_of_notMem b (List.nodup_cons.mp z.2.1).1).mp p).2.2
  rw [P.symm]
  exact a k (by rw [f]; exact List.mem_cons_self)

variable {D} (C : D.Cartan)
namespace Cartan
include C

theorem rotate_t {l : List I} {i j k : I} (h : P.Step l i j) (g : P.Step l j k)
    (a : Kˣ) : MulAut.conj (D.n l) (D.t i j a) = D.t j k a := by
  rw [t,map_mul,C.advance h,C.advance g]; rfl

theorem fix_t (i j k : I) (a : Kˣ) :
    MulAut.conj (D.t i j a) (D.t j k a) = D.t j k a := by
  rw [t,t,map_mul MulAut.conj,MulAut.mul_apply,map_mul,C.central,C.central,map_mul,C.central,C.central]

theorem weights {l : List I} {i j k : I} (d : l.Nodup) (h : P.Step l i j)
    (g : P.Step l j k) (a : Kˣ) (x : K) :
    MulAut.conj (D.t i j a) ((D.R i).X x) = (D.R i).X (a*x) ∧
    MulAut.conj (D.t j k a) ((D.R i).X x) = (D.R i).X (↑(a⁻¹)*x) := by
  have b := separation d h g
  obtain ⟨_,_,_,e,_⟩ := h
  have f := (C.action i j a).pos
  rw [e,zpow_neg_one] at f
  have u := (C.action i k a).pos
  rw [b,zpow_zero] at u
  constructor
  · rw [t,map_mul,MulAut.mul_apply,f,(Weight.diagonal (D.R i) a).pos,
      ←mul_assoc,←Units.val_mul,pow_two,mul_inv_cancel_right]
  rw [t,map_mul,MulAut.mul_apply,u,Units.val_one,one_mul,f]

end Cartan

end Roots

end QIso.Supplement.SimplyLaced
