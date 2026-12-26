import Supplement.SmallDegree.Annihilator

/-!
# Binary character labels

Each annihilator is contained in the set of labels seen at some
point of the action. The set is closed under passage from a
nonzero vector to its entire quadratic level.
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

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V]

def label (z : R) : group P →* Multiplicative K where
  toFun g := Multiplicative.ofAdd (O.B z.val (param P g).val)
  map_one' := congrArg Multiplicative.ofAdd (by
    rw [param_zero,Submodule.coe_zero,O.B.zero_right])
  map_mul' g h := congrArg Multiplicative.ofAdd (by
    rw [param_add,Submodule.coe_add,O.B.add]
    rfl)

def seen (X : Type w) [MulAction (Derived O) X] : Set R :=
  {z | ∃ x : X, MulAction.stabilizer (group P) x ≤ (label P z).ker}

variable [Finite K] (q : Nat.card K = 2) (X : Type w) [MulAction (Derived O) X]

omit [Finite K] in
theorem included (x : X) :
    (annihilator P q (MulAction.stabilizer (group P) x) : Set R) ⊆ seen P X := by
  intro z h
  refine ⟨x,fun g m => MonoidHom.mem_ker.mpr ?_⟩
  exact congrArg Multiplicative.ofAdd (orthogonal P q _ ⟨z,h⟩ m)

omit [Finite V] [Finite K] in
theorem prime (q : Nat.card K = 2) : PrimeLine (Multiplicative K) := by
  intro a n u
  by_cases b : u = 1
  · exact ⟨0,(zpow_zero _).trans b.symm⟩
  have h : Nat.card (Multiplicative K) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans q
  exact ⟨1,(zpow_one _).trans (((Nat.card_eq_two_iff' 1).mp h).unique n b)⟩

theorem capacity [Finite X] (hi : 7 ≤ finrank K V) (q : Nat.card K = 2) :
    Nat.card (seen P X) ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  letI : Finite (group P →* Multiplicative K) := Index.finiteHom
  let f (z : seen P X) : Support (group P) X (Multiplicative K) := ⟨label P z.val,z.property⟩
  apply le_trans _ (support_bound (group P) X (prime q))
  apply Nat.card_le_card_of_injective f
  intro y z e
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply P.residual.B.reg
  intro w
  obtain ⟨g,h⟩ := exists_param P hi w
  have t : O.B y.val.val (param P g).val = O.B z.val.val (param P g).val :=
    Multiplicative.ofAdd.injective
      (DFunLike.congr_fun (congrArg (fun v : Support (group P) X (Multiplicative K) => v.val) e) g)
  rw [unique P (spec P g) h] at t
  rw [P.residual.B.sub_left,sub_eq_zero]
  exact t

theorem saturated (hi : 7 ≤ finrank K V) {y : R} (h : y ∈ seen P X) (n : y ≠ 0) :
    ∀ z : Shell P.residual y, z.val ∈ seen P X := by
  intro z
  let χ : Support (group P) X (Multiplicative K) := ⟨label P y,h⟩
  have v (g : group P) (w : R) (a : Param P g.val w) :
      χ.val g = Multiplicative.ofAdd (O.B y.val w.val) := by
    rw [←unique P (spec P g) a]
    rfl
  obtain ⟨ψ,t⟩ := move_support P hi χ (f := Multiplicative.ofAdd) (fun _ _ => rfl) y n v z
  have e : label P z.val = ψ.val :=
    MonoidHom.ext fun g => (t g _ (spec P g)).symm
  unfold seen
  simp only [Set.mem_setOf_eq,e]
  exact ψ.property

end QIso.Supplement.SmallDegree
