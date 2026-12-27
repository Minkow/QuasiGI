import Supplement.Mirror.Plane

/-!
# Correcting a residual reflection by the opposite plane

The commutator exchanges the pivot lines and acts on the
perpendicular summand by the inverse of the original reflection.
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

def Across (P : Pair O) (j : V ≃ₗ[K] V) :=
  j ∈ Recognition.Derived O ∧ ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
    j P.u = a • P.v ∧ j P.v = b • P.u

theorem Across.nonzero (m : Across P j) : O.B P.u (j P.u) ≠ 0 := by
  obtain ⟨_,a,b,r,_,e,_⟩ := m
  rw [e,O.B.scale,P.uv]
  exact mul_ne_zero r (neg_ne_zero.mpr (eta_ne O))

theorem Across.twice (m : Across P j) : ∃ a : K, a ≠ 0 ∧ (j*j) P.u = a • P.u := by
  obtain ⟨_,a,b,r,t,e,f⟩ := m
  exact ⟨a*b,mul_ne_zero r t,by rw [LinearEquiv.mul_apply,e,map_smul,f,smul_smul]⟩

theorem Across.append (m : Across P j) (k : h ∈ Recognition.Derived O)
    (r : h P.u = P.u) (s : h P.v = P.v) : Across P (j*h) := by
  obtain ⟨i,a,b,t,w,e,f⟩ := m
  exact ⟨(Recognition.Derived O).mul_mem i k,a,b,t,w,
    by rw [LinearEquiv.mul_apply,r,e],by rw [LinearEquiv.mul_apply,s,f]⟩

theorem exchange (n : a ≠ 0) (k : O.B.ε * O.B.σ a = a)
    (r : Moves O (P.v + a • P.u) a g) :
    g P.u = (-a⁻¹) • P.v ∧ g P.v = (-a) • P.u := by
  constructor
  · rw [r,O.B.add_left,O.B.scale_left,P.vu,P.uu,mul_zero,add_zero,one_div,
      smul_add,inv_smul_smul₀ n,neg_smul]
    abel
  have q : O.B.σ a * -O.s.η = a := by rw [mul_comm,←O.sign,k]
  rw [r,O.B.add_left,O.B.scale_left,P.vv,P.uv,zero_add,q,div_self n,one_smul,neg_smul]
  abel

theorem opposite [Finite K] [Finite V] (hi : PolarRange O)
    {w : P.part.rest} (n : w ≠ 0) (m : O.B.allowed w.val a)
    (b : O.marked = true → O.q w.val = a) (k : O.B.ε * O.B.σ a = a) :
    ∃ j, Across P j ∧ ∀ (x y : P.part.rest),
      x.val = y.val - (O.B w.val y.val / a) • w.val → j x.val = y.val := by
  obtain ⟨h,i,e⟩ := transfer hi n m b
  obtain ⟨g,q,r⟩ := reflect m b
  have s := r.conj i
  rw [e] at s
  obtain ⟨u,v⟩ := exchange m.1 k s
  have f (x : V) : ⁅h,g⁆ (g x) = (h*g*h⁻¹) x := by
    rw [commutatorElement_def,LinearEquiv.mul_apply,show g⁻¹ (g x) = x from g.symm_apply_apply x]
  refine ⟨⁅h,g⁆,⟨Subgroup.commutator_mem_commutator i q,-a⁻¹,-a,
    neg_ne_zero.mpr (inv_ne_zero m.1),neg_ne_zero.mpr m.1,?_,?_⟩,?_⟩
  · have z := f P.u
    rwa [r.fixes (O.B.flip_zero (left P w)),u] at z
  · have z := f P.v
    rwa [r.fixes (O.B.flip_zero (right P w)),v] at z
  intro x y p
  rw [p,←r,f]
  exact s.fixes (by rw [O.B.add_left,O.B.scale_left,left,right,mul_zero,zero_add])

end QIso.Supplement.Mirror
