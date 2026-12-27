import Supplement.Mirror.Sign
import Supplement.Mirror.Weights

/-!
# A signed cycle on the three remaining axes

The square is transitive on the residual lines and preserves
the pivot line.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

variable {z : Fin 3 → P.part.rest}

structure Cycle (P : Pair O) (z : Fin 3 → P.part.rest) (j : V ≃ₗ[K] V) : Prop where
  across : Across P j
  first : j (z 0).val = (z 1).val
  next : j (z 1).val = (z 2).val
  last : j (z 2).val = -(z 0).val

theorem cycle [Finite K] [Finite V] (hi : PolarRange O)
    (p : Axes P.residual.B z a) (q : Determined O) : ∃ j, Cycle P z j := by
  obtain ⟨j,b,e,r,t⟩ := signed hi p q
  obtain ⟨g,i,x,y,k,l,f⟩ := p.swap q (by decide : (1 : Fin 3) ≠ 2)
  obtain ⟨h,m,u,v,a,c,s⟩ := p.swap q (by decide : (0 : Fin 3) ≠ 1)
  have w := f 0 (by decide) (by decide)
  have o := s 2 (by decide) (by decide)
  have d := comm_apply g h (z 0).val
  rw [w,a,k] at d
  have y' := comm_apply g h (z 1).val
  rw [k,o,c,w] at y'
  have x' := comm_apply g h (z 2).val
  rw [l,c,o,l] at x'
  have fix {w : V} (p : g w = w) (q : h w = w) : ⁅g,h⁆ w = w := by
    have z := comm_apply g h w
    rwa [p,q,p] at z
  exact ⟨j*⁅g,h⁆,b.append (Subgroup.commutator_mem_commutator i m) (fix x u) (fix y v),
    by rw [LinearEquiv.mul_apply,x',r],by rw [LinearEquiv.mul_apply,d,t],
    by rw [LinearEquiv.mul_apply,y',e]⟩

theorem Cycle.diag (y : Cycle P z j) (r : Diagonal P z h) :
    Diagonal P z (j*h*j⁻¹) := by
  apply r.conj y.across
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact ⟨2,-1,neg_ne_zero.mpr one_ne_zero,by rw [y.last,neg_smul,one_smul]⟩
  · exact ⟨0,1,one_ne_zero,by rw [one_smul,y.first]⟩
  exact ⟨1,1,one_ne_zero,by rw [one_smul,y.next]⟩

theorem Cycle.spread (y : Cycle P z j) (m : j ∈ H)
    (p : Axes P.residual.B z a) (d : finrank K P.part.rest = 3)
    (e : (z 1).val ∈ growth H (singular_u P)) :
    ∀ w : P.part.rest, w.val ∈ growth H (singular_u P) := by
  obtain ⟨c,n,r⟩ := y.across.twice
  have i := inside O y.across.1
  have move {x : V} (v : x ∈ growth H (singular_u P)) :=
    SmallRank.move_line v (H.mul_mem m m) ((fullGroup O).mul_mem i i) r n
  have u := move e
  rw [LinearEquiv.mul_apply,y.next,y.last,Submodule.neg_mem_iff] at u
  have v := move u
  rw [LinearEquiv.mul_apply,y.first,y.next] at v
  apply p.covers d
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact u
  · exact e
  exact v

end QIso.Supplement.Mirror
