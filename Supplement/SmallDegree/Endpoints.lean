import Supplement.FullDegree.Fixing
import Supplement.Recognition.Opposite
import Supplement.Index.MatrixOrder

/-!
# Counting images of a hyperbolic pair

The stabilizer of both vectors acts faithfully on the residual
space. The second image lies in the chart of the first one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

def point (O : Model K V) (x : V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | g ∈ fullGroup O ∧ g x = x}
  one_mem' := ⟨(fullGroup O).one_mem,rfl⟩
  mul_mem' {g h} r s := ⟨(fullGroup O).mul_mem r.1 s.1,by
    rw [LinearEquiv.mul_apply,s.2,r.2]⟩
  inv_mem' {g} r := ⟨(fullGroup O).inv_mem r.1,g.symm_apply_eq.mpr r.2.symm⟩

def both (P : Pair O) : Subgroup (V ≃ₗ[K] V) :=
  point O P.u ⊓ point O P.v

variable [Finite V] [Finite K]

theorem counting (P : Pair O) :
    Nat.card (fullGroup O) ≤ (Nat.card (Shell O 0)-1) *
      (Nat.card K ^ (finrank K V - 2) * width O * Nat.card (both P)) := by
  letI := Implementer.finiteLinear K V
  letI : FiniteDimensional K (Rest P) := Module.Finite.of_finite
  let z : Shell O 0 := ⟨0,rfl,rfl⟩
  have p : Nat.card (fullGroup O) ≤ Nat.card {y : Shell O 0 // y ≠ z} * Nat.card (point O P.u) := by
    let f (g : fullGroup O) : {y : Shell O 0 // y ≠ z} :=
      ⟨⟨g.val P.u,(g.property.1 _ _).trans (P.uu.trans (O.B.zero_right 0).symm),
        (g.property.2 _).trans (P.qu.trans (q_origin O).symm)⟩,
        fun e => (pair_nz P).1 (g.val.injective ((congrArg (fun v : Shell O 0 => v.val) e).trans
          (map_zero g.val).symm))⟩
    apply Index.label_count _ Subtype.val Subtype.val_injective f
    intro x y h
    exact ⟨(fullGroup O).mul_mem ((fullGroup O).inv_mem y.property)
      x.property,y.val.symm_apply_eq.mpr
        (congrArg (fun v : {y : Shell O 0 // y ≠ z} => v.val.val) h)⟩
  rw [Index.except_one] at p
  let f (g : point O P.u) : UnitVectors O P.u :=
    ⟨g.val P.v,(show Singular O P.v from ⟨P.vv,P.qv⟩).image g.property.1,
      by simpa only [g.property.2] using (g.property.1.1 P.v P.u).trans P.vu⟩
  have b : Nat.card (point O P.u) ≤ Nat.card (UnitVectors O P.u) * Nat.card (both P) := by
    apply Index.label_count _ Subtype.val Subtype.val_injective f
    intro x y h
    have k := (point O P.u).mul_mem ((point O P.u).inv_mem y.property) x.property
    exact ⟨k,k.1,y.val.symm_apply_eq.mpr (congrArg Subtype.val h)⟩
  rw [unit_count,Module.natCard_eq_pow_finrank (K := K) (V := Rest P),rest_rank] at b
  exact p.trans (Nat.mul_le_mul_left _ b)


omit [Finite K] in
theorem restrict (P : Pair O) :
    Nat.card (both P) ≤ Nat.card (fullGroup P.residual) := by
  letI := Implementer.finiteLinear K P.part.rest
  letI : FiniteDimensional K P.part.rest := Module.Finite.of_finite
  let f (g : both P) : P.part.rest →ₗ[K] P.part.rest :=
    (g.val.toLinearMap.comp P.part.rest.subtype).codRestrict _
      (stay P g.property.1.1 g.property.1.2 g.property.2.2)
  have j (g : both P) : Function.Injective (f g) := fun x y h =>
    Subtype.ext (g.val.injective (congrArg Subtype.val h))
  let r (g : both P) : fullGroup P.residual :=
    ⟨LinearEquiv.ofInjectiveEndo (f g) (j g),fun x y => g.property.1.1.1 x.val y.val,
      fun x => g.property.1.1.2 x.val⟩
  apply Nat.card_le_card_of_injective r
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have a : g.val (P.project x).val = h.val (P.project x).val :=
    congrArg (fun l : fullGroup P.residual => (l.val (P.project x)).val) e
  have t := P.recover x
  rw [P.part.apply] at t
  change (P.read x).1 • P.u + (P.read x).2 • P.v + (P.project x).val = x at t
  rw [←t,map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    g.property.1.2,g.property.2.2,h.property.1.2,h.property.2.2,a]

theorem peel_nonzero (P : Pair O) :
    Nat.card (fullGroup O) ≤ (Nat.card (Shell O 0)-1) *
      (Nat.card K ^ (finrank K V - 2) * width O * Nat.card (fullGroup P.residual)) :=
  (counting P).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (restrict P)))

theorem peel_level (P : Pair O) (h : width O = 1) :
    Nat.card (fullGroup O) ≤ Nat.card (Shell O 0) *
      (Nat.card K ^ (finrank K V - 2) * Nat.card (fullGroup P.residual)) := by
  have a := peel_nonzero P
  rw [h,mul_one] at a
  exact a.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem peel (P : Pair O) (h : width O = 1) :
    Nat.card (fullGroup O) ≤ Nat.card K ^ finrank K V *
      (Nat.card K ^ (finrank K V - 2) * Nat.card (fullGroup P.residual)) := by
  have a : Nat.card (Shell O 0) ≤ Nat.card V :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V)] at a
  exact (peel_level P h).trans (Nat.mul_le_mul_right _ a)

end QIso.Supplement.SmallDegree
