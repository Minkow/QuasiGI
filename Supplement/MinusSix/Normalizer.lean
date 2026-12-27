import Supplement.MinusSix.Permutations

/-!
# The translation is a commutator

Doubling conjugates a translation to its square. Checking this
on the residual differences alone would leave the action on
the hyperbolic plane undetermined.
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

theorem Simplex.ext (t : Simplex P.residual p a) (r : Ordinary O) (s : Small K)
    (n : a ≠ 0) (d : finrank K P.part.rest = 4)
    (u : g P.u = h P.u) (v : g P.v = h P.v)
    (k : ∀ i, g (p i-p 0).val = h (p i-p 0).val) : g = h := by
  let L := (g.toLinearMap-h.toLinearMap).comp P.part.rest.subtype
  have m (w : P.part.rest) : w ∈ LinearMap.ker L ↔ g w.val = h w.val := by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.sub_apply,sub_eq_zero]
    rfl
  ext x
  obtain ⟨⟨⟨a,b⟩,w⟩,rfl⟩ := P.part.split.surjective x
  rw [P.part.apply]
  change g (a • P.u + b • P.v + w.val) = h (a • P.u + b • P.v + w.val)
  have y := (m _).mp (t.all (r.restrict P) s n d (U := LinearMap.ker L)
    (fun i => (m _).mpr (k i)) w)
  rw [map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,u,v,y]

theorem normalizes (t : Simplex P.residual p a) (r : Ordinary O) (s : Small K)
    (n : a ≠ 0) (d : finrank K P.part.rest = 4)
    (m : Mirror.Across P j) (l : Acts p j (fun i => 2*i))
    (u : h P.u = P.u) (v : h P.v = P.v) (k : Acts p h (fun i => i+1)) :
    j*h*j⁻¹ = h*h := by
  obtain ⟨_,a,b,_,_,e,f⟩ := m
  have z : j*h = h*h*j := by
    apply t.ext r s n d
    · rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,u,e,map_smul,LinearEquiv.mul_apply,v,v]
    · rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,v,f,map_smul,LinearEquiv.mul_apply,u,u]
    intro i
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,k,l,l,LinearEquiv.mul_apply,k,k]
    dsimp only
    simp only [mul_add,mul_one,add_assoc,one_add_one_eq_two]
  rw [z,mul_inv_cancel_right]

theorem translation (q : j*h*j⁻¹ = h*h) (m : j ∈ fullGroup O) (k : h ∈ fullGroup O) :
    h ∈ Recognition.Derived O := by
  have y := Subgroup.commutator_mem_commutator m k
  rwa [commutatorElement_def,q,mul_inv_cancel_right] at y

end QIso.Supplement.MinusSix
