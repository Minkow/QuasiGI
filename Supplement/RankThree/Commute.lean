import Supplement.RankThree.Spread

/-!
# A commuting linear block for groups without long roots

The two short roots on the first two positive and first two
negative vectors commute with the local linear block. It suffices
to check the linear shears sharing one of their endpoints.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankThree
open Module Submodule Subgroup Isometry PolarPair
open Polar hiding step
open Recognition Trim FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {C : Chart O 3} {i j k : Fin 3}
  {H : Subgroup (V ≃ₗ[K] V)} {g h : V ≃ₗ[K] V} {a b : K}

open _root_.Matrix (SpecialLinearGroup)
open FixedPair

theorem shear (z : NoLong O) (s : PolarPair.Short O (E C 0) (E C 1) g ∨
      PolarPair.Short O (F C 0) (F C 1) g) (u : g ∈ fullGroup O)
    (ij : i ≠ j) (p : (0 : Fin 3) = i ∨ (1 : Fin 3) = i)
    (q : (0 : Fin 3) = j ∨ (1 : Fin 3) = j) (c : K) :
    linear C (BlockTest.move K ij c) * g = g * linear C (BlockTest.move K ij c) := by
  have t := elementary_step C ij c
  rcases s with m|m
  · have b : PolarPair.Short O (E C 0) ((1 : K) • E C 1) g := by rwa [one_smul]
    apply either_point z (singE C i) (nzE C i) _ (EE C i) t.swap.scale p b (linear_iso _ _) u
    rw [O.B.scale,O.B.scale,EF,if_neg ij,mul_zero,mul_zero]
  have b : PolarPair.Short O (F C 0) ((1 : K) • F C 1) g := by rwa [one_smul]
  apply either_point z (singF C j) (nzF C j) _ (FF C j) t q b (linear_iso _ _) u
  rw [O.B.scale,FE,if_neg ij.symm,mul_zero]

theorem block (z : NoLong O) (s : PolarPair.Short O (E C 0) (E C 1) g ∨
      PolarPair.Short O (F C 0) (F C 1) g) (u : g ∈ fullGroup O)
    (A : SpecialLinearGroup (Fin 3) K) (v : Rotation.Local (first_edge le_rfl) A) :
    Commute (linear C A) g := by
  let L := (Subgroup.centralizer {g}).comap (linear C)
  apply Subgroup.mem_centralizer_singleton_iff.mp (show A ∈ L from ?_)
  apply v L
  · intro c
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (shear z s u (first_edge le_rfl) (Or.inl rfl) (Or.inr rfl) c)
  intro c
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (shear z s u (first_edge le_rfl).symm (Or.inr rfl) (Or.inl rfl) c)

end QIso.Supplement.RankThree
