import Supplement.SmallDegree.Central
import Supplement.LowPolar.Fixed

/-!
# The exact width in the unitary case

A nonzero admissible parameter identifies the scalar fibre
with the fixed field. Two independent fixed-field coordinates
then account for every element of the matrix field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index SmallDegree

variable [Finite K]

theorem fixed_units (s : QIso.Parabolic.Shape K) :
    Nat.card (LowPolar.fixedUnits s) ≤ Nat.card {x : K // s.σ x = x} - 1 := by
  let F := {x : K // s.σ x = x}
  let f (x : LowPolar.fixedUnits s) : {b : F // b ≠ (⟨0,map_zero _⟩ : F)} :=
    ⟨⟨x.val.val,(divU_iff _ _).mp x.property⟩,fun e => x.val.ne_zero (congrArg Subtype.val e)⟩
  have v := Nat.card_le_card_of_injective f (fun _ _ e => Subtype.ext (Units.ext
    (congrArg (fun u : {b : F // b ≠ (⟨0,map_zero _⟩ : F)} => u.val.val) e)))
  rw [except_one] at v
  exact v

theorem fixed_square (s : QIso.Parabolic.Shape K) (t : Twisted s) :
    Nat.card K = Nat.card {x : K // s.σ x = x} ^ 2 := by
  let F := {x : K // s.σ x = x}
  obtain ⟨a,h⟩ := t
  let j (b : F × F) := b.1.val + a*b.2.val
  have i : Function.Injective j := by
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    change x.val + a*y.val = z.val + a*w.val at e
    have r := congrArg s.σ e
    rw [map_add,map_add,map_mul,map_mul,x.property,y.property,z.property,w.property] at r
    have b : y = w := by
      apply Subtype.ext
      apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      linear_combination r - e
    subst w
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  have b := Nat.card_le_card_of_injective j i
  rw [Nat.card_prod,←sq] at b
  apply le_antisymm _ b
  have v : Nat.card (LowPolar.fixedUnits s) ≤ Nat.card F-1 := fixed_units s
  letI : Nonempty F := ⟨⟨0,map_zero _⟩⟩
  have k : 0 < Nat.card F := Nat.card_pos
  exact (LowPolar.field_square s).trans
    (Nat.pow_le_pow_left (by omega : Nat.card (LowPolar.fixedUnits s)+1 ≤ Nat.card F) _)

theorem width_square (P : Pair O) (t : Twisted O.s) :
    Nat.card K = width O ^ 2 := by
  obtain ⟨a,n,h⟩ := RankOne.partner_parameter P (Or.inl t)
  let F := {x : K // O.s.σ x = x}
  have r (x : F) : Admissible O (a*x.val) := by
    refine ⟨?_,fun m => by rw [h.2 m,zero_mul]⟩
    change a*x.val = O.s.η * O.s.σ (a*x.val)
    rw [map_mul,x.property,←mul_assoc]
    exact congrArg (· * x.val) h.1
  let j (x : F) : Parameters O := ⟨_,r x⟩
  have i : Function.Injective j := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ n (congrArg (fun x : Parameters O => x.val) e))
  have s : Function.Surjective j := by
    intro x
    have b : O.s.σ (x.val / a) = x.val / a := by
      have u : x.val = O.s.η * O.s.σ x.val := x.property.1
      have v : a = O.s.η * O.s.σ a := h.1
      rw [map_div₀]
      exact (mul_div_mul_left _ _ (eta_ne O)).symm.trans (by rw [←u,←v])
    exact ⟨⟨_,b⟩,Subtype.ext (mul_div_cancel₀ _ n)⟩
  rw [fixed_square O.s t,show width O = Nat.card F from
    (Nat.card_congr (Equiv.ofBijective j ⟨i,s⟩)).symm]

end QIso.Supplement.FiveDegree
