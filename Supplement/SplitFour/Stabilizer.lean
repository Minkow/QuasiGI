import Supplement.SplitFour.Flags
import Supplement.SmallDegree.Narrow
import Supplement.SmallDegree.Recurrence
import Supplement.Conic.Coordinates

/-!
# The stabilizer of the ordered pair

Its restriction to the second split plane is faithful. That
plane admits exactly two choices of a singular line, followed
by a choice of nonzero scale.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SplitFour
open Module Submodule Subgroup Isometry PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
open Recognition Trim LowPolar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {H : Subgroup (V ≃ₗ[K] V)}
  {x y z : V} {g : V ≃ₗ[K] V} {T : Type v} [Group T]
open FixedPair
variable (C : Chart O 2)
local notation "S" => SpecialLinearGroup (Fin 2) K

open Hyperbolic SmallDegree FullDegree
local notation "P" => planePair C 0

theorem rest_pair : Nonempty (Pair (planePair C 0).residual) := by
  have a : E C 1 ∈ (P).part.rest := by
    apply ((P).part.orth _).mpr
    intro y
    change O.B (y.1 • E C 0 + y.2 • F C 0) _ = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,EE,FE,if_neg (by decide),
      mul_zero,mul_zero,zero_add]
  have b : F C 1 ∈ (P).part.rest := by
    apply ((P).part.orth _).mpr
    intro y
    change O.B (y.1 • E C 0 + y.2 • F C 0) _ = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,EF,if_neg (by decide),FF,
      mul_zero,mul_zero,zero_add]
  exact ⟨⟨⟨_,a⟩,⟨_,b⟩,EE _ _ _,FF _ _ _,(FE C 1 1).trans (if_pos rfl),
    (singE C 1).2,(singF C 1).2⟩⟩

variable [Finite V] [Finite K]

theorem split_order (Q : Pair O) (d : finrank K V = 2) (w : width O = 1) :
    Nat.card (fullGroup O) ≤ 2*(Nat.card K-1) := by
  letI : FiniteDimensional K Q.part.rest := Module.Finite.of_finite
  haveI : Subsingleton Q.part.rest := finrank_zero_iff.mp
    (show finrank K Q.part.rest = 0 by have := Q.rank; omega)
  haveI : Subsingleton (fullGroup Q.residual) := ⟨fun _ _ =>
    Subtype.ext (LinearEquiv.ext fun _ => Subsingleton.elim _ _)⟩
  haveI : Nonempty (Shell Q.residual 0) := ⟨⟨0,rfl,rfl⟩⟩
  have s : Nat.card (Shell Q.residual 0) = 1 := Nat.card_unique
  have m : Nat.card (fullGroup Q.residual) = 1 := Nat.card_unique
  have k := peel_nonzero Q
  rw [singular_count Q,s,d,w,m,show 2-2 = 0 by decide,pow_zero,mul_one,mul_one,
    mul_one,mul_one,mul_one] at k
  have l : 2 ≤ Nat.card K := Finite.one_lt_card
  omega

theorem bound (n : NoLong O) (dim : finrank K V = 4) :
    Nat.card (both (planePair C 0)) ≤ 2*(Nat.card K-1) := by
  obtain ⟨f,⟨x,a⟩,_⟩ := shape (planePair C 0) n
  have t : ¬ Flat O := fun p => a ((Conic.Data.null_iff _).mpr (p x))
  have r := width_one f t
  obtain ⟨Q⟩ := rest_pair C
  exact (SmallDegree.restrict _).trans (split_order Q (by have := (planePair C 0).rank; omega)
    r)

theorem count (n : NoLong O) (dim : finrank K V = 4) :
    Nat.card (fullGroup O) ≤ 2*(Nat.card K-1)*Nat.card (product C n).range := by
  letI := Implementer.finiteLinear K V
  let A := (product C n).range
  let f (p : both (planePair C 0) × A) : fullGroup O :=
    ⟨p.2.val*p.1.val,(fullGroup O).mul_mem (in_full C n p.2.property) p.1.property.1.1⟩
  have s : Function.Surjective f := by
    intro b
    obtain ⟨g,m,u,v⟩ := pairs C dim n _ b.property
    have j : g⁻¹*b.val ∈ fullGroup O := (fullGroup O).mul_mem
      ((fullGroup O).inv_mem (in_full C n m)) b.property
    exact ⟨(⟨g⁻¹*b.val,⟨j,g.symm_apply_eq.mpr u.symm⟩,j,g.symm_apply_eq.mpr v.symm⟩,
      ⟨g,m⟩),Subtype.ext (mul_inv_cancel_left g b.val)⟩
  have k := Nat.card_le_card_of_surjective f s
  rw [Nat.card_prod] at k
  exact k.trans (Nat.mul_le_mul_right _ (bound C n dim))

end QIso.Supplement.SplitFour
