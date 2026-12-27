import Supplement.AffinePolar.Translations
import Supplement.RankTwo.Coefficients

/-!
# A diagonal for a residual direction

Interchange the two projective points and commute the interchange
with a dilation on the first hyperbolic pair. The lift of the
interchange can have arbitrary scalar factors. Both cancel.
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

variable {G : Type u} [Group G]

theorem balanced [Finite K] [Finite V] (hi : PolarRange O)
    (C : Cover (Recognition.Derived O) G) (P : Pair O)
    (r : P.part.rest) (s : Singular P.residual r) (n : r ≠ 0) (b : K) (nb : b ≠ 0) :
    ∃ g : Recognition.Derived O, g.val P.v = b⁻¹ • P.v ∧ g.val r.val = b • r.val := by
  have u := (pair_nz P).2
  have v : r.val ≠ 0 := fun t => n (Subtype.ext t)
  have p : Singular O P.v := ⟨P.vv,P.qv⟩
  have q : Singular O r.val := s
  let X : PolarPoint O := Point.ofVec K u p
  let Y : PolarPoint O := Point.ofVec K v q
  have i : P.v ∈ X.line := Point.ofVec_mem K u p
  have j : r.val ∈ Y.line := Point.ofVec_mem K v q
  have e : X ≠ Y := by
    intro l
    obtain ⟨c,_,h⟩ := X.transfer Y u v i j l
    have k := P.vu
    rw [h,O.B.scale_left,left_zero,mul_zero] at k
    exact zero_ne_one k
  obtain ⟨f,l,t⟩ := polar_pairs hi C e e.symm ⟨Orth.flip,Orth.flip⟩
  obtain ⟨f,rfl⟩ := C.onto f
  obtain ⟨a,_,m⟩ := Point.transfer _ _ (f.val.map_ne_zero_iff.mpr u) v
    (C.act_mem (polar_admits O) f i) j l
  obtain ⟨c,_,k⟩ := Point.transfer _ _ (f.val.map_ne_zero_iff.mpr v) u
    (C.act_mem (polar_admits O) f j) i t
  obtain ⟨d,w,_,r',z⟩ := SmallRank.dilation P (Units.mk0 b nb)
  change d P.v = b⁻¹ • P.v at r'
  have y := z _ (FullDegree.left P r) (FullDegree.right P r)
  have l : d.symm (f.val P.v) = f.val P.v := d.symm_apply_eq.mpr (by rw [m,map_smul,y])
  have t : d.symm (f.val r.val) = b • f.val r.val := by
    apply d.symm_apply_eq.mpr
    rw [k,map_smul,map_smul,r',smul_comm b c,smul_inv_smul₀ nb]
  refine ⟨⟨_,Subgroup.commutator_mem_commutator w
    ((fullGroup O).inv_mem (inside O f.property))⟩,?_,?_⟩
  · dsimp only
    rw [commutatorElement_def,inv_inv]
    change d (f.val.symm (d.symm (f.val P.v))) = _
    rw [l,f.val.symm_apply_apply,r']
  dsimp only
  rw [commutatorElement_def,inv_inv]
  change d (f.val.symm (d.symm (f.val r.val))) = _
  rw [t,map_smul,f.val.symm_apply_apply,map_smul,y]

end QIso.Supplement.AffinePolar
