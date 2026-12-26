import Supplement.AffinePolar.Boundary
import Supplement.ProjectiveLine.Field
import Supplement.PolarPair.Residual

/-!
# Translations on the boundary lines

Only agreement of the two permutation actions is required. For a
fixed residual direction, conjugating the available slides realizes
all translations as affine permutations on its boundary line.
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

open PolarPair FullDegree

def Translates (e : PolarPoint O ≃ PolarPoint D) (P : Pair O) : Prop :=
  ∀ (r : P.part.rest), Singular P.residual r → r ≠ 0 → ∀ c : K,
    ∃ g : W ≃ₗ[K] W, (∀ y, Link e P.u y → Link e P.u (g y)) ∧
      ∀ t y, Link e (edge P r t) y → Link e (edge P r (t+c)) (g y)

variable {G : Type u} [Group G] {C : Cover (Recognition.Derived O) G}
  {E : Cover (Recognition.Derived D) G}

theorem Link.move {r : W} (h : Link e x r)
    (m : Matches (polarAction C) (polarAction E) e)
    (g : Recognition.Derived O) (j : Recognition.Derived D) (l : C.π g = E.π j) :
    Link e (g.val x) (j.val r) := by
  obtain ⟨X,p,q⟩ := h.hit
  refine ⟨g.val.map_ne_zero_iff.mpr h.nx,j.val.map_ne_zero_iff.mpr h.nr,
    _,C.act_mem (polar_admits O) g p,?_⟩
  unfold polarAction at m
  rw [m,l]
  exact E.act_mem _ j q

theorem translates [Finite K] [Finite V]
    (room : 5 ≤ finrank K V)
    (P : Pair O) (m : Matches (polarAction C) (polarAction E) e) : Translates e P := by
  intro r _ n c
  obtain ⟨z,t⟩ := P.residual.unit n
  have u : twist O ≠ 0 := left_ne_zero_of_mul_eq_one (cancel O)
  let w := O.s.σ.symm (c / twist O) • z
  have a : twist O * O.B w.val r.val = c := by
    change twist O * P.residual.B (O.s.σ.symm _ • z) r = c
    rw [P.residual.B.scale_left,t,mul_one,P.residual.twist]
    change twist O * O.s.σ (O.s.σ.symm _) = c
    rw [O.s.σ.apply_symm_apply,mul_div_cancel₀ _ u]
  obtain ⟨f,b,d,l⟩ := residual_slide room (singular_u P) (left P w)
  let g : Recognition.Derived O := ⟨f,b⟩
  obtain ⟨j,k⟩ := E.onto (C.π g)
  have i : g.val P.u = P.u := l.fixes P.uu (left_zero P w)
  have h (v : K) : g.val (edge P r v) = edge P r (v+c) := by
    rw [edge,map_add,map_smul,i,edge,add_smul]
    have y : g.val r.val = r.val + c • P.u := by rw [←a]; exact l.perp (left P r)
    rw [y]
    abel
  refine ⟨j.val,fun y p => ?_,fun v y p => ?_⟩
  · simpa only [i] using p.move m g j k.symm
  simpa only [h] using p.move m g j k.symm

theorem Translates.additive (l : Translates e P) (h : Based e P Q) (p : Link e v.val w.val)
    {f : K ≃ K} (z : f 0 = 0) (t : ∀ a : K, Link e (edge P v a) (edge Q w (f a))) :
    ∀ a c : K, f (a+c) = f a + f c := by
  apply ProjectiveLine.translation_law f z
  intro c
  obtain ⟨g,u,i⟩ := l v p.residue_good.1 p.residue_good.2 c
  obtain ⟨a,_,x⟩ := (u _ h.fst).same h.fst
  have r := i 0 _ (t 0)
  rw [zero_add,z,show edge Q w 0 = w.val by rw [edge,zero_smul,add_zero]] at r
  obtain ⟨b,n,y⟩ := r.same (t c)
  refine ⟨b⁻¹*a,f c,fun k => ?_⟩
  have j := (i k _ (t k)).right (inv_ne_zero n)
  have q : b⁻¹ • g (edge Q w (f k)) = edge Q w (b⁻¹*a*f k + f c) := by
    rw [edge,map_add,map_smul,x,y,smul_add,inv_smul_smul₀ n,edge,edge,
      smul_smul,smul_smul,add_assoc,←add_smul]
    congr 2
    ring
  rw [q] at j
  exact edge_unique (t _) j p.symm.residue_good.2

end QIso.Supplement.AffinePolar
