import Supplement.AffinePolar.Base

/-!
# Coordinates on a line through the point at infinity

Once a residual direction and its representative have been matched,
there is a unique image coordinate for each point of the line.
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

variable {e : PolarPoint O ≃ PolarPoint D} {P : Pair O} {Q : Pair D}
  {v z : P.part.rest} {w t : Q.part.rest}

theorem Link.residue_good (h : Link e v.val w.val) :
    Singular P.residual v ∧ v ≠ 0 := ⟨h.source,fun t => h.nx (by rw [t,Submodule.coe_zero])⟩

theorem edge_scale {c d : K} (n : v ≠ 0) (p : c • edge P v a = d • edge P v b) :
    c = d ∧ c*a = d*b := by
  have h := congrArg (fun u => O.B P.v u) p
  dsimp only at h
  rw [O.B.scale,O.B.scale,edge_read,edge_read] at h
  rw [edge,edge,smul_add,smul_add,smul_smul,smul_smul,h] at p
  exact ⟨smul_left_injective K (show v.val ≠ 0 from fun k => n (Subtype.ext k))
    (add_right_cancel p),h⟩

theorem edge_unique {u : V} (h : Link e u (edge Q w a)) (k : Link e u (edge Q w b))
    (n : w ≠ 0) : a = b := by
  obtain ⟨c,_,p⟩ := h.same k
  obtain ⟨i,j⟩ := edge_scale n ((one_smul K _).trans p)
  rwa [←i,one_mul,one_mul] at j

theorem Based.boundary [Finite W] (h : Based e P Q) (p : Link e v.val w.val) (a : K) :
    ∃ b : K, Link e (edge P v a) (edge Q w b) := by
  obtain ⟨l,n⟩ := p.residue_good
  obtain ⟨u,k⟩ := lift e (edge_nz P n a) (edge_singular P l a)
  have x := O.B.flip_zero (edge_perp P v a)
  have y : O.B (edge P v a) v.val = 0 := by
    rw [edge,O.B.add_left,O.B.scale_left,FullDegree.left,mul_zero,add_zero]
    exact l.1
  have m : edge P v a ∈ plane K P.u v.val :=
    Submodule.add_mem _ (plane_R K _ _) (Submodule.smul_mem _ _ (plane_L K _ _))
  obtain ⟨i,j,t⟩ := coords (h.fst.join p k h.col x y m)
  have d : j ≠ 0 := by
    intro z
    rw [z,zero_smul,add_zero] at t
    have l : i ≠ 0 := fun r => k.nr (t.symm.trans (by rw [r,zero_smul]))
    have s : Link e P.u u := t ▸ h.fst.right l
    obtain ⟨c,_,r⟩ := k.symm.same s.symm
    exact edge_not n a (mem_span_singleton.mpr ⟨c,r.symm⟩)
  have r := k.right (inv_ne_zero d)
  rw [←t,smul_add,inv_smul_smul₀ d,smul_smul,add_comm] at r
  exact ⟨_,r⟩

theorem Based.perm [Finite W] [Finite K] (h : Based e P Q) (p : Link e v.val w.val) :
    ∃ f : K ≃ K, f 0 = 0 ∧ ∀ a, Link e (edge P v a) (edge Q w (f a)) := by
  choose g t using h.boundary p
  have j : Function.Injective g := by
    intro a b k
    have s := t a
    rw [k] at s
    exact edge_unique s.symm (t b).symm p.residue_good.2
  have r : Link e (edge P v 0) (edge Q w 0) := by simpa only [edge,zero_smul,add_zero] using p
  exact ⟨Equiv.ofBijective g ⟨j,Finite.surjective_of_injective j⟩,
    edge_unique (t _) r p.symm.residue_good.2,t⟩

end QIso.Supplement.AffinePolar
