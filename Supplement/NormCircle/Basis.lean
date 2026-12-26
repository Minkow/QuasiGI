import Supplement.NormCircle.Lift

/-!
# The anisotropic complement as a norm space

No prescribed field extension is required. Anisotropy of
the plane implies that its quadratic algebra is a field.
Norm-one multiplication and conjugation then give a commutator
in the ambient derived group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.NormCircle
open Module Subgroup
universe v
variable {K : Type v} [Field K] {c d : K}

open Polar Isometry
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {X : Type v} [AddCommGroup X] [Module K X]
  {P : Pair O} {g : V ≃ₗ[K] V}

theorem basis [Finite V] (dim : finrank K V = 2) (h : ∀ x, O.s.σ x = x)
    (v : ∀ z, O.N z = 0 → z = 0) :
    ∃ (c d m : K) (i : Extension c d ≃ₗ[K] V), Anisotropic c d ∧
      ∀ z, O.N (i z) = m * norm c d z := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  haveI := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  obtain ⟨x,b⟩ := exists_ne (0 : V)
  obtain ⟨a,c,d,m,_,_,k⟩ := BinaryForm.normalize dim h ⟨x,fun t => b (v x t)⟩
  let i := (components c d).trans a
  have r (z : Extension c d) : O.N (i z) = m * norm c d z := by
    rw [k,BinaryForm.refineForm,show i z = a (components c d z) from rfl,a.symm_apply_apply]
    rfl
  refine ⟨c,d,m,i,fun z u => ?_,r⟩
  exact i.map_eq_zero_iff.mp (v _ (by rw [r,u,mul_zero]))

structure Rotor (P : Pair O) (g : V ≃ₗ[K] V) : Prop where
  mem : g ∈ Recognition.Derived O
  first : g P.u = P.u
  second : g P.v = P.v
  power : ∀ m : ℕ, Nat.card K + 1 ∣ 2*m → g^m = 1
  off : ∃ x y : P.part.rest, g x.val = y.val ∧ y ∉ (K ∙ x : Submodule K P.part.rest)

theorem rotate [Finite V] [Finite K] (P : Pair O) (dim : finrank K V = 4)
    (h : ∀ x, O.s.σ x = x) (q : 3 < Nat.card K)
    (v : ∀ z, P.residual.N z = 0 → z = 0) :
    ∃ g, Rotor P g := by
  obtain ⟨c,d,m,i,b,t⟩ := basis (O := P.residual) (by have := P.rank; omega) h v
  obtain ⟨x,n,l,w⟩ := root b q
  have p : ∃ y, O.N y ≠ 0 := by
    refine ⟨(i 1).val,fun z => one_ne_zero (i.map_eq_zero_iff.mp (v _ z))⟩
  let a := spin n
  let j := bar c d
  have s : lift P i a ∈ fullGroup O := preserve P i h p a (fun z => by
    rw [t,t,spin_preserves])
  have u : lift P i j ∈ fullGroup O := preserve P i h p j (fun z => by
    rw [t,t,bar_norm])
  have k := perp P i ⁅a,j⁆
  refine ⟨lift P i ⁅a,j⁆,⟨?_,k.1,k.2,?_,?_⟩⟩
  · rw [map_commutatorElement]
    exact commutator_mem_commutator s u
  · intro y z
    rw [←map_pow,period n l y z,map_one]
  refine ⟨i 1,i (⁅a,j⁆ 1),on_rest P i _ _,fun r => moves n w ?_⟩
  obtain ⟨z,u⟩ := Submodule.mem_span_singleton.mp r
  exact Submodule.mem_span_singleton.mpr ⟨z,i.injective (by rw [map_smul,u])⟩

end QIso.Supplement.NormCircle
