import Supplement.StandardSocles.Families
import Supplement.StandardSocles.Minimum

/-!
# Matching the action hypotheses with the numerical hypothesis

The numerical condition for the search requires only the
nonalternating groups outside the classical rows. Even the
outer order assumption in this derivation can be restricted
to those groups. The uniform version is used independently
for the sharper table estimate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.StandardSocles
open Overlap Factors Diagonal Subgroup MulAction SimpleOrders JointWeight
universe u

def Outside (T : Type u) [Group T] : Prop :=
  (∀ l, ¬ Factors.Alternating T l) ∧ ¬ Standard T

/-- Sufficient numerical input, stated with the concrete presentations. -/
def Orders : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    Outside T → Nat.card (MulAut T) ≤ leastIndex T ^ 16

/-- Only the simple group itself in minimum faithful transitive
degree is needed from the non-standard base theorem. -/
def MinimalBase : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T → Outside T →
    ∀ (X : Type u) [Finite X] [Nontrivial X] [MulAction T X],
      IsLeast (degrees T) (Nat.card X) → IsPreprimitive T X →
      Function.Injective (toPermHom T X) → Bases.HasBase T X 7

def OuterAtMinimum (T : Type u) [Group T] : Prop :=
  ∀ n : ℕ, IsLeast (degrees T) n → Nat.card (Out T) ≤ n

def UniformOuter : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T → OuterAtMinimum T

def OutsideOuter : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T → Outside T →
    OuterAtMinimum T

theorem Orders.nonclassical (a : Orders.{u}) : Nonclassical.{u} :=
  fun T _ _ _ na alt c => a T na ⟨alt,fun h => c (h.classical na)⟩

theorem Orders.residual (a : Orders.{u}) : Residual.{u} :=
  a.nonclassical.residual

theorem MinimalBase.seven (b : MinimalBase.{u}) : Seven.{u} := by
  intro T _ _ _ na alt c X _ _ _ d
  exact b T na ⟨alt,fun h => c (h.source na)⟩ X (d.symm ▸ least T)

/-- Classical groups and the other explicit presentations already
have the soluble outer quotient needed for the table bound. -/
theorem OutsideOuter.remaining (o : OutsideOuter.{u}) : RemainingOuter.{u} :=
  fun T _ _ _ na h => o T na
    ⟨fun l e => h (.inl ⟨l,e⟩),fun e => h (.inr (.inl (.inl (e.classical na))))⟩
    _ (least T)

theorem UniformOuter.order (o : UniformOuter.{u}) : OuterOrder.{u} :=
  fun T _ _ _ na => o T na _ (least T)

theorem UniformOuter.restrict (o : UniformOuter.{u}) : OutsideOuter.{u} :=
  fun T _ _ _ na _ => o T na

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

/-- The quantifiers in the two assumptions refer to the same least
degree. No extension to automorphisms, or agreement on an orbit
of subgroups, is required. -/
theorem MinimalBase.power (b : MinimalBase.{u}) (o : OutsideOuter.{u}) (na : Nonabelian T)
    (a : Outside T) : Nat.card (MulAut T) ≤ leastIndex T ^ 8 := by
  have m := least T
  obtain ⟨X,_,_,_,tr,i,d⟩ := m.1
  haveI := faithful_nontrivial i
  have s := b T na a X (d.symm ▸ m) (primitive d) i
  exact of_short_base d s (o T na a _ m)

theorem MinimalBase.orders (b : MinimalBase.{u}) (o : OutsideOuter.{u}) : Orders.{u} :=
  fun U _ _ _ na a => (b.power o na a).trans
    (Nat.pow_le_pow_right (leastIndex_pos U) (by decide : 8 ≤ 16))

end QIso.Supplement.StandardSocles
