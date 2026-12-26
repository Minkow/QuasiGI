import Supplement.RankOne.Long

/-!
# Two coordinates for a hyperbolic plane

With an admissible nonzero coefficient d, use B(v,-) and
d B(u,-) as coordinates. The fixed-field elementary matrices
then act as the two groups of long translations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankOne
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]
open LowPolar SmallRank Recognition Trim Hyperbolic
variable {H : Subgroup (V ≃ₗ[K] V)} {P : Pair O}
  {w : V} {a d : K}

open _root_.Matrix (SpecialLinearGroup)
abbrev Ground (s : Parabolic.Shape K) :=
  RingHom.eqLocusField s.σ.toRingHom (RingHom.id K)

def coords (P : Pair O) (d : K) : V →ₗ[K] (Fin 2 → K) :=
  LinearMap.pi ![O.B.right P.v,d • O.B.right P.u]

theorem zero_coord (x : V) : coords P d x 0 = O.B P.v x := rfl

theorem one_coord (x : V) : coords P d x 1 = d * O.B P.u x := rfl

theorem bijective [Finite V] (dim : finrank K V = 2) (P : Pair O) (n : d ≠ 0) :
    Function.Bijective (coords P d) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have a : Function.Surjective (coords P d) := by
    intro x
    refine ⟨x 0 • P.u + (x 1 / (d * -O.s.η)) • P.v,funext (Fin.forall_fin_two.mpr ⟨?_,?_⟩)⟩
    · rw [zero_coord,O.B.add,O.B.scale,P.vu,mul_one,O.B.scale,P.vv,mul_zero,add_zero]
    rw [one_coord,O.B.add,O.B.scale,P.uu,mul_zero,zero_add,O.B.scale,P.uv,
      mul_left_comm,div_mul_cancel₀ _ (mul_ne_zero n (neg_ne_zero.mpr (eta_ne O)))]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dim,finrank_pi,Fintype.card_fin])).mpr a,a⟩

variable {F : Type v} [Field F] (φ : F →+* K) (b : V ≃ₗ[K] (Fin 2 → K))

def transport : SpecialLinearGroup (Fin 2) F →* (V ≃ₗ[K] V) where
  toFun A := (b.trans (SpecialLinearGroup.toLin' (SpecialLinearGroup.map φ A))).trans b.symm
  map_one' := by
    ext x
    simp
  map_mul' A B := by
    ext x
    simp

theorem transport_move {i j : Fin 2} (ij : i ≠ j) (t : F) (x : V) :
    b (transport φ b (BlockTest.move F ij t) x) =
      b x + Function.update (0 : Fin 2 → K) i (φ t * b x j) := by
  change b (b.symm (SpecialLinearGroup.toLin' (SpecialLinearGroup.map φ
    (BlockTest.move F ij t)) (b x))) = _
  rw [b.apply_symm_apply,SpecialLinearGroup.toLin'_apply,Matrix.toLin'_apply,
    SpecialLinearGroup.map_apply_coe]
  simp [BlockTest.move,Matrix.transvection,map_add,Matrix.add_mulVec,Matrix.single_mulVec,
    RingHom.mapMatrix_apply,Matrix.map_single]

variable (h : ∀ x, b x = coords P d x)

include h in
theorem transport_upper (t : F) :
    Long O P.u (d*φ t) (transport φ b (BlockTest.move F (by decide : (0 : Fin 2) ≠ 1) t)) := by
  intro x
  apply b.injective
  rw [transport_move,h x,h]
  apply funext
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Pi.add_apply,Function.update_self,zero_coord,one_coord,O.B.add,O.B.scale,P.vu]
    ring
  simp [one_coord,O.B.add,O.B.scale,P.uu]

include h in
theorem transport_lower (n : d ≠ 0) (t : F) :
    Long O P.v ((d * -O.s.η)⁻¹*φ t)
      (transport φ b (BlockTest.move F (by decide : (1 : Fin 2) ≠ 0) t)) := by
  intro x
  apply b.injective
  rw [transport_move,h x,h]
  apply funext
  rw [Fin.forall_fin_two]
  constructor
  · rw [Pi.add_apply,Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),zero_coord,zero_coord,
      O.B.add,O.B.scale,P.vv,mul_zero]; rfl
  simp only [Pi.add_apply,Function.update_self,zero_coord,one_coord,O.B.add,O.B.scale,P.uv]
  have y := eta_ne O
  field_simp

end QIso.Supplement.RankOne
