import Supplement.NormCircle.Rotation
import Supplement.BinaryForm.Orthogonal
import Supplement.FixedPair.Axis

/-!
# Extending a rotation by the identity

The two-dimensional summand is perpendicular to a chosen
hyperbolic pair. An isometry of the summand extends across
the pair, including when there is a quadratic marking.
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

variable (P) (i : X ≃ₗ[K] P.part.rest)

def lift : (X ≃ₗ[K] X) →* (V ≃ₗ[K] V) where
  toFun f := (P.part.split.symm.trans
    ((LinearEquiv.refl K (K × K)).prodCongr ((i.symm.trans f).trans i))).trans P.part.split
  map_one' := by
    ext v
    obtain ⟨⟨a,z⟩,rfl⟩ := P.part.split.surjective v
    simp
  map_mul' f h := by
    ext v
    obtain ⟨⟨a,z⟩,rfl⟩ := P.part.split.surjective v
    simp

theorem evaluate (f : X ≃ₗ[K] X) (a : K × K) (z : X) :
    lift P i f (P.part.split (a,i z)) = P.part.split (a,i (f z)) := by
  simp [lift]


theorem on_plane (f : X ≃ₗ[K] X) (a : K × K) :
    lift P i f (P.part.put a) = P.part.put a := by
  have h := evaluate P i f a 0
  simp only [map_zero,P.part.apply,Submodule.coe_zero,add_zero] at h
  exact h

theorem on_rest (f : X ≃ₗ[K] X) (z : X) :
    lift P i f (i z).val = (i (f z)).val := by
  have h := evaluate P i f 0 z
  simp only [P.part.apply,map_zero,zero_add] at h
  exact h

theorem perp (f : X ≃ₗ[K] X) :
    lift P i f P.u = P.u ∧ lift P i f P.v = P.v := by
  have a := on_plane P i f (1,0)
  have b := on_plane P i f (0,1)
  change lift P i f ((1 : K) • P.u + (0 : K) • P.v) = (1 : K) • P.u + (0 : K) • P.v at a
  change lift P i f ((0 : K) • P.u + (1 : K) • P.v) = (0 : K) • P.u + (1 : K) • P.v at b
  simp only [one_smul,zero_smul,add_zero,zero_add] at a b
  exact ⟨a,b⟩

theorem preserve (h : ∀ x, O.s.σ x = x) (p : ∃ v, O.N v ≠ 0)
    (f : X ≃ₗ[K] X) (k : ∀ z, P.residual.N (i (f z)) = P.residual.N (i z)) :
    lift P i f ∈ fullGroup O := by
  obtain ⟨v,b⟩ := p
  apply BinaryForm.of_norm h b
  intro y
  obtain ⟨⟨a,x⟩,rfl⟩ := P.part.split.surjective y
  obtain ⟨z,rfl⟩ := i.surjective x
  rw [evaluate,P.part.apply,P.part.apply,O.orthogonal ((P.part.orth _).mp (i (f z)).property a),
    O.orthogonal ((P.part.orth _).mp (i z).property a)]
  exact congrArg (_ + ·) (k z)

end QIso.Supplement.NormCircle
