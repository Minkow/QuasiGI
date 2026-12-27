import Supplement.MinusSix.Reflection

/-!
# Two permutations of the simplex

On the labels modulo five use translation by one and doubling.
Translation fixes both endpoints of the hyperbolic plane. The
three transpositions in doubling exchange the endpoint lines.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MinusSix
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w z u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

variable {p : I → P.part.rest}

theorem triple (x : Mirror.Across P g) (y : Mirror.Across P h)
    (z : Mirror.Across P j) : Mirror.Across P (g*(h*j)) := by
  obtain ⟨l,a,b,r,s,u,v⟩ := x
  obtain ⟨k,c,d,t,w,i,o⟩ := y
  obtain ⟨m,e,f,p,q,A,B⟩ := z
  exact ⟨(Recognition.Derived O).mul_mem l ((Recognition.Derived O).mul_mem k m),
    e*(d*a),f*(c*b),mul_ne_zero p (mul_ne_zero w r),mul_ne_zero q (mul_ne_zero t s),
    by rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,A,map_smul,o,map_smul,map_smul,u,
      mul_smul,mul_smul],
    by rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,B,map_smul,i,map_smul,map_smul,v,
      mul_smul,mul_smul]⟩

/-- The cycle (1 2 4 3) is the multiplier two. -/
theorem double (x : I) :
    Equiv.swap 1 2 (Equiv.swap 2 4 (Equiv.swap 4 3 x)) = 2*x := by
  have v := ZMod.val_lt x
  have t : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 3 := by omega
  rw [←ZMod.natCast_zmod_val x]
  rcases t with y|y|y|y|y <;> rw [y] <;> decide

variable [Finite V]

theorem Simplex.linear (t : Simplex P.residual p a) (r : Ordinary O)
    (n : a ≠ 0) (π : Equiv.Perm I) :
    ∃ g ∈ fullGroup O, g P.u = P.u ∧ g P.v = P.v ∧ Acts p g π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,(fullGroup O).one_mem,rfl,rfl,fun _ _ => rfl⟩
  | swap_mul f i j e ih =>
    obtain ⟨h,l,u,v,y⟩ := ih
    obtain ⟨g,m,k,d,b⟩ := t.transposition r n e
    exact ⟨g*h,(fullGroup O).mul_mem m l,by rw [LinearEquiv.mul_apply,u,k],
      by rw [LinearEquiv.mul_apply,v,d],b.mul y⟩

theorem Simplex.doubling [Finite K] (t : Simplex P.residual p a) (r : Ordinary O)
    (n : a ≠ 0) (hi : PolarRange O) :
    ∃ j, Mirror.Across P j ∧ Acts p j (fun i => 2*i) := by
  obtain ⟨g,x,u⟩ := t.across r n hi (by decide : (1 : I) ≠ 2)
  obtain ⟨h,y,v⟩ := t.across r n hi (by decide : (2 : I) ≠ 4)
  obtain ⟨j,z,w⟩ := t.across r n hi (by decide : (4 : I) ≠ 3)
  refine ⟨_,triple x y z,?_⟩
  intro k l
  dsimp only
  rw [←double k,←double l]
  exact u.mul (v.mul w) k l

end QIso.Supplement.MinusSix
