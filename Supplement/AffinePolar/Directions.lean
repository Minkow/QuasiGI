import Supplement.AffinePolar.Graph
import Supplement.AffinePolar.Multiplier

/-!
# Directions at infinity and perpendicular hyperplanes

The points u and v determine both the affine chart and its
residual directions. A singular direction z is recovered on the
line through v and v + z.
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

variable {A : P.part.rest ≃+ Q.part.rest}
  (h : Based e P Q) (d : Nonempty (Pair Q.residual)) (g : ∀ v, Graph e P Q v (A v))

variable [Finite K] [Finite W]

include h d g

theorem chart_zero (p : Singular P.residual z) :
    Link e (chart P z.val 0) (chart Q (A z).val 0) := by
  have t : Singular O (chart P z.val 0) := by
    rw [chart,zero_smul,add_zero]
    exact (show Singular O z.val from p).add ⟨P.vv,P.qv⟩ (right_zero P z)
  obtain ⟨w,b,l⟩ := h.chart t
  have r := Graph.unique (show Graph e P Q z w from ⟨0,b,l⟩) (g z) h d
  have a := h.snd.orth l h.col
  rw [chart_coeff P (right_zero P z),chart_coeff Q (right_zero Q w)] at a
  rw [a.mp rfl,r] at l
  exact l

theorem direction (p : Singular P.residual z) (n : z ≠ 0) : Link e z.val (A z).val := by
  obtain ⟨w,m⟩ := h.residue n p
  have f := chart_zero h d g p
  rw [chart,chart,zero_smul,zero_smul,add_zero,add_zero] at f
  have s : O.B (z.val + P.v) P.v = 0 := by rw [O.B.add_left,right_zero,P.vv,add_zero]
  have t : O.B (z.val + P.v) z.val = 0 := by rw [O.B.add_left,FullDegree.right,add_zero]; exact p.1
  obtain ⟨a,b,l⟩ := coords (h.snd.join m f h.col s t
    (Submodule.add_mem _ (plane_R K _ _) (plane_L K _ _)))
  have r := congrArg (fun y => D.B y Q.u) l
  dsimp only at r
  rw [D.B.add_left,D.B.scale_left,D.B.scale_left,D.B.add_left,Q.vu,
    left_zero,left_zero,mul_zero,add_zero,zero_add,mul_one] at r
  have u := D.B.σ.injective (r.trans (map_one _).symm)
  rw [u,one_smul,add_comm] at l
  have k := add_right_cancel l
  have j : b ≠ 0 := fun t => n (A.injective (by
    rw [map_zero]
    exact Subtype.ext (k.symm.trans (by rw [t,zero_smul,Submodule.coe_zero]))))
  rw [←k]
  exact m.right j

theorem rays : Rays P.residual Q.residual A := by
  constructor
  · intro x p c
    by_cases k : x = 0
    · exact ⟨0,by rw [k,smul_zero,map_zero,smul_zero]⟩
    have l (a : K) : ∃ b : K, A (a • x) = b • A x := by
      by_cases n : a = 0
      · exact ⟨0,by rw [n,zero_smul,zero_smul,map_zero]⟩
      have v := direction h d g (p.scale a) (smul_ne_zero n k)
      obtain ⟨b,_,t⟩ := v.same ((direction h d g p k).left n)
      exact ⟨b,Subtype.ext t⟩
    choose f m using l
    have i : Function.Injective f := by
      intro a b t
      apply smul_left_injective K k
      apply A.injective
      rw [m,m,t]
    obtain ⟨a,rfl⟩ := Finite.surjective_of_injective i c
    exact ⟨a,m a⟩
  intro x p v
  by_cases k : x = 0
  · rw [k,map_zero,P.residual.B.zero_left,Q.residual.B.zero_left]
  obtain ⟨a,b,l⟩ := g v
  have u := (direction h d g p k).orth l h.col
  rwa [chart,O.B.add,O.B.add,O.B.scale,left_zero,right_zero,mul_zero,add_zero,add_zero,
    chart,D.B.add,D.B.add,D.B.scale,left_zero,right_zero,mul_zero,add_zero,add_zero] at u

end QIso.Supplement.AffinePolar
