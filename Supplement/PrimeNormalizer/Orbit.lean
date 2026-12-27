import Supplement.PrimeNormalizer.Fixed

/-!
# The contribution of one fixed label

If the ambient action is transitive, the number of fixed labels
divides the index of the Sylow subgroup in its normalizer. For
a single orbit the same statement applies to its fixed labels.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {p q : ℕ} [Fact p.Prime]
variable {X : Type u} [MulAction G X]

theorem orbit_order (G : Type v) [Group G] [MulAction G X] (x : X) :
    Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G x),←Subgroup.index_eq_card,
    Subgroup.index_mul_card]

theorem orbit_index {H : Subgroup G} {x : X} (h : x ∈ Fix H X) :
    Nat.card (orbit H.normalizer x) * Nat.card H ∣ Nat.card H.normalizer := by
  have q : H.subgroupOf H.normalizer ≤ stabilizer H.normalizer x :=
    fun y m => mem_stabilizer_iff.mpr (h ⟨y.val,m⟩)
  have k := card_dvd_of_le q
  rw [Nat.card_congr (subgroupOfEquivOfLe H.le_normalizer).toEquiv] at k
  exact dvd_trans (mul_dvd_mul_left _ k) (dvd_of_eq (orbit_order H.normalizer x))

variable [Finite G]

theorem orbit_fixed (P : Sylow p G) {x : X} (a : x ∈ Fix P.toSubgroup X) :
    orbit (P : Subgroup G).normalizer x = Fix P.toSubgroup X ∩ orbit G x := by
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨keeps a g.property,⟨g.val,rfl⟩⟩
  rintro ⟨b,g,h⟩
  obtain ⟨t,m,e⟩ := align P a b h
  exact ⟨⟨t,m⟩,e⟩

theorem fixed_index (P : Sylow p G) (X : Type u)
    [MulAction G X] [IsPretransitive G X] (a : (Fix P.toSubgroup X).Nonempty) :
    Nat.card (Fix P.toSubgroup X) * Nat.card P ∣ Nat.card (P : Subgroup G).normalizer := by
  obtain ⟨x,t⟩ := a
  have d := orbit_index t
  rw [orbit_fixed P t,orbit_eq_univ,Set.inter_univ] at d
  exact d

end QIso.Supplement.Witt
