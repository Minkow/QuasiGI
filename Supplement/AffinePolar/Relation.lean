import Supplement.AffinePolar.Frame

/-!
# Corresponding nonzero representatives

The relation allows independent rescaling. On a totally singular
line, the double perpendicular argument needs no extra pair. A
separating vector can be corrected along the point being tested.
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

structure Link (e : PolarPoint O ≃ PolarPoint D) (x : V) (r : W) : Prop where
  nx : x ≠ 0
  nr : r ≠ 0
  hit : ∃ X, x ∈ X.line ∧ r ∈ (e X).line

variable {e : PolarPoint O ≃ PolarPoint D} {r s t : W}

theorem Link.symm (a : Link e x r) : Link e.symm r x := by
  obtain ⟨X,h,k⟩ := a.hit
  exact ⟨a.nr,a.nx,e X,k,by rw [e.symm_apply_apply]; exact h⟩

theorem Link.source (a : Link e x r) : Singular O x := by
  obtain ⟨X,h,_⟩ := a.hit
  exact X.singular h

theorem Link.target (a : Link e x r) : Singular D r := a.symm.source

theorem lift (e : PolarPoint O ≃ PolarPoint D) (n : x ≠ 0) (p : Singular O x) :
    ∃ r, Link e x r := by
  let X := Point.ofVec K n p
  exact ⟨_,n,(e X).nz,X,Point.ofVec_mem K n p,(e X).mem⟩

theorem Link.right (h : Link e x r) (n : a ≠ 0) : Link e x (a • r) := by
  obtain ⟨X,p,k⟩ := h.hit
  exact ⟨h.nx,smul_ne_zero n h.nr,X,p,(e X).line.smul_mem _ k⟩

theorem Link.left (h : Link e x r) (n : a ≠ 0) : Link e (a • x) r :=
  (h.symm.right n).symm

theorem Link.same (h : Link e x r) (k : Link e x s) : ∃ a : K, a ≠ 0 ∧ r = a • s := by
  obtain ⟨X,p,q⟩ := h.hit
  obtain ⟨Y,v,w⟩ := k.hit
  exact (e X).transfer (e Y) h.nr k.nr q w (congrArg e (X.same Y h.nx p v))

theorem Link.orth (h : Link e x r) (k : Link e y s) (c : Collineation e) :
    O.B x y = 0 ↔ D.B r s = 0 := by
  obtain ⟨X,p,q⟩ := h.hit
  obtain ⟨Y,v,w⟩ := k.hit
  rw [←orth_rep h.nx k.nx p v,←orth_rep h.nr k.nr q w,c X Y]

theorem test [Finite V] (s : Singular O z) (u : O.B z x = 0) (v : O.B z y = 0)
    (h : ∀ w, w ≠ 0 → Singular O w → O.B w x = 0 → O.B w y = 0 → O.B w z = 0) :
    z ∈ plane K x y := by
  by_contra n
  obtain ⟨f,t,b⟩ := functional n
  obtain ⟨w,p⟩ := represents O.B f
  have j (r : V) : O.B w r = f r := DFunLike.congr_fun p _
  obtain ⟨a,l,m,k⟩ := O.adjust s.1 s.2 ((j _).trans b)
  have d : w + a • z ≠ 0 := fun e => zero_ne_one (by rw [e,O.B.zero_left] at l; exact l)
  exact one_ne_zero (l.symm.trans (h _ d ⟨m,k⟩
    (by rw [O.B.add_left,O.B.scale_left,u,j,t _ (plane_L K _ _),mul_zero,add_zero])
    (by rw [O.B.add_left,O.B.scale_left,v,j,t _ (plane_R K _ _),mul_zero,add_zero])))

theorem Link.join [Finite W] (h : Link e x r) (k : Link e y s) (l : Link e z t)
    (c : Collineation e) (u : O.B z x = 0) (v : O.B z y = 0) (m : z ∈ plane K x y) :
    t ∈ plane K r s := by
  apply test l.target ((l.orth h c).mp u) ((l.orth k c).mp v)
  intro w n a p q
  obtain ⟨b,j⟩ := lift e.symm n a
  exact (j.symm.orth l c).mp (perp_plane ((j.symm.orth h c).mpr p)
    ((j.symm.orth k c).mpr q) _ m)

end QIso.Supplement.AffinePolar
