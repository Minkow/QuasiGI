import Supplement.Mirror.Fixed
import Supplement.Mirror.Opposite
import Supplement.SmallRank.Offset

/-!
# Recovering a residual eigenline before the second linear action

The two scalar differences are nonzero on the chosen line.
Only after recovering every parameter on that line do we
separate the translation from the second generator.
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

theorem fill (s : Singular O x) (p : O.B x w = 0) (l : HasSlide H O x w)
    (i : h ∈ fullGroup O) (m : h ∈ H) (e : h x = x)
    (r : h w = a • w) (q : Spans a) : w ∈ growth H s := by
  have b := l.conj m i
  rw [e,r] at b
  refine ⟨p,fun t => ?_⟩
  obtain ⟨n,k,z⟩ := q t
  rw [z,add_smul,mul_smul]
  exact (Pivot.multiples s p l n).add
    (Pivot.multiples s (by rw [O.B.scale,p,mul_zero]) b k) s
      (by rw [O.B.scale,p,mul_zero]) (by rw [O.B.scale,O.B.scale,p,mul_zero,mul_zero])

theorem eigen (s : Singular O x) (p : O.B x w = 0)
    (i : h ∈ fullGroup O) (m : h ∈ H) (e : h x = x)
    (r : h w = a • w) (q : Spans a) (n : a ≠ 1) (k : f w = b • w) (u : b ≠ 1)
    (l : HasSlide H O x ((w-f w)-h (w-f w))) : w ∈ growth H s := by
  let c := (1-b)*(1-a)
  have z : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr u.symm) (sub_ne_zero.mpr n.symm)
  have y : (w-f w)-h (w-f w) = c • w := by
    rw [k,show w - b • w = (1-b) • w by rw [sub_smul,one_smul],map_smul,r]
    unfold c
    rw [mul_smul,←smul_sub,sub_smul 1 a w,one_smul]
  rw [y] at l
  rw [←Submodule.smul_mem_iff _ z]
  exact fill s (by rw [O.B.scale,p,mul_zero]) l i m e
    (by rw [map_smul,r,smul_comm]) q

theorem span (P : Pair O) {U : Submodule K V}
    (x : P.u ∈ U) (b : ∀ w : P.part.rest, w.val ∈ U)
    (v : V) (p : O.B P.u v = 0) : v ∈ U := by
  have t := P.focus v p
  rw [P.part.apply] at t
  rw [←t]
  change (O.B P.v v) • P.u + (0 : K) • P.v + (P.project v).val ∈ U
  rw [zero_smul,add_zero]
  exact U.add_mem (U.smul_mem _ x) (b _)

variable [Finite V] [Finite K]

theorem pair {T : Type v} [Group T] [IsSimpleGroup T]
    (hi : PolarRange O) (e : T ≃* Projectivization (fullGroup O))
    (w : P.part.rest) (i : h ∈ Recognition.Derived O) (u : h P.u = P.u)
    (v : h P.v = P.v) (k : Pivot.Packed O P.u h) (j' : Across P j)
    (m : Commute h (j*h*j⁻¹)) (r : h w.val = a • w.val)
    (s : Spans a) (n : a ≠ 1) (l : (j*h*j⁻¹) w.val = b • w.val) (c : b ≠ 1)
    (finish : ∀ (H : Subgroup (V ≃ₗ[K] V)), H ≤ fullGroup O → Pivot.Centered H O P.u →
      h ∈ H → j ∈ H →
      w.val ∈ growth H (singular_u P) →
      ∀ z : P.part.rest, z.val ∈ growth H (singular_u P)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  apply Pivot.pair hi (singular_u P) (left P w) k j'.1 j'.nonzero e
  intro H sub d t g a' z b' p
  have q : j*h*j⁻¹ ∈ fullGroup O := by
    apply inside O
    exact (Recognition.Derived O).mul_mem ((Recognition.Derived O).mul_mem j'.1 i)
      ((Recognition.Derived O).inv_mem j'.1)
  have y : (j*h*j⁻¹) P.u = P.u := by
    obtain ⟨_,_,b,_,n,_,l⟩ := j'
    have f : j (b⁻¹ • P.v) = P.u := by rw [map_smul,l,inv_smul_smul₀ n]
    rw [←f,LinearEquiv.mul_apply,show j⁻¹ (j _) = b⁻¹ • P.v from j.symm_apply_apply _,
      LinearEquiv.mul_apply,map_smul,v]
  have p' := Pivot.twice (singular_u P) (left P w) b' (inside O i) u q y d p rfl m
  have x := eigen (singular_u P) (left P w) (inside O i) d u r s n l c p'
  have f := prescribe (available x) (singular_u P) (nz_u P) (left P w) sub t b' z
  exact span P (own _ _) (finish H sub t d ((H.mul_mem_cancel_left f).mp p) x)

end QIso.Supplement.Mirror
