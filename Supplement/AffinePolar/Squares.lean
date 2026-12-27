import Supplement.AffinePolar.Balanced
import Supplement.AffinePolar.Directions
import Supplement.LinearPair.Squares

/-!
# Scalar transport along one axis

Normalize a diagonal at the point defining the affine origin.
Its eigenvalue ratio runs over all nonzero squares. Conjugating a
scalar by the chart map commutes with these ratios. Differences
of squares recover every scalar, even over the smallest fields.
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
  {A : P.part.rest ≃+ Q.part.rest} {G : Type u} [Group G]
  {C : Cover (Recognition.Derived O) G} {E : Cover (Recognition.Derived D) G}
  [Finite K] [Finite W] (h : Based e P Q) (q : Nonempty (Pair Q.residual))
  (u : ∀ v, Graph e P Q v (A v)) (m : Matches (polarAction C) (polarAction E) e)
include h q u m

theorem on_square {g : Recognition.Derived O} {j : Recognition.Derived D}
    (l : C.π g = E.π j) (nb : b ≠ 0) (r : g.val P.v = b⁻¹ • P.v)
    (t : j.val Q.v = c • Q.v) {z : P.part.rest} (s : Singular P.residual z)
    (k : g.val z.val = b • z.val) :
    j.val (A z).val = c • (A (b^2 • z)).val := by
  by_cases n : z = 0
  · simp [n]
  have p := direction h q u s n
  have i := p.move m g j l
  rw [k] at i
  obtain ⟨d,_,x⟩ := i.same (p.left nb)
  have v := ((chart_zero h q u s).move m g j l).left nb
  have y := chart_zero h q u (s.scale (b^2))
  simp only [chart,zero_smul,add_zero,map_add,k,r,t,smul_add,smul_inv_smul₀ nb,
    smul_smul] at v
  simp only [chart,zero_smul,add_zero,Submodule.coe_smul_of_tower,sq] at y
  obtain ⟨a,_,e⟩ := v.same y
  rw [smul_add] at e
  have w := congrArg (fun x => D.B x Q.u) e
  dsimp only at w
  rw [x,D.B.add_left,D.B.add_left,D.B.scale_left,D.B.scale_left,D.B.scale_left,
    D.B.scale_left,left_zero,left_zero,Q.vu,mul_zero,mul_zero,mul_one,mul_one,
    zero_add,zero_add] at w
  have ca := D.B.σ.injective w
  subst a
  rw [sq]
  exact add_right_cancel e

theorem scalar_axis [Finite V] (hi : PolarRange O) {z : P.part.rest}
    (s : Singular P.residual z) (n : z ≠ 0) (a t : K) :
    A.symm (a • A (t • z)) = t • A.symm (a • A z) := by
  obtain ⟨l,p⟩ := (rays h q u).line z s a
  have each (b : K) : A.symm (a • A (b^2 • z)) = b^2 • A.symm (a • A z) := by
    by_cases nb : b = 0
    · simp [nb]
    obtain ⟨g,r,k⟩ := balanced hi C P z s n b nb
    obtain ⟨j,w⟩ := E.onto (C.π g)
    have i := h.snd.move m g j w.symm
    rw [r] at i
    obtain ⟨c,f,gc⟩ := i.same (h.snd.left (inv_ne_zero nb))
    have x := on_square h q u m w.symm nb r gc s k
    have y := on_square h q u m w.symm nb r gc (s.scale l)
      (by change g.val (l • z.val) = b • l • z.val; rw [map_smul,k,smul_comm l b])
    rw [p] at y
    change j.val (a • (A z).val) = _ at y
    rw [map_smul,x,smul_comm a c] at y
    rw [←p,A.symm_apply_apply,A.symm_apply_eq]
    exact Subtype.ext (smul_right_injective _ f y)
  obtain ⟨b,c,e⟩ := SL.difference t
  rw [←e,sub_smul,map_sub,smul_sub,map_sub,each,each,sub_smul]

end QIso.Supplement.AffinePolar
