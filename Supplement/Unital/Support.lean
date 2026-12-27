import Supplement.Unital.Index
import Supplement.Fusion.Mass

/-!
# The support of a fused central subgroup

A nontrivial character detects an orbit with many central suborbits.
Uniform fixed point counts on the nonidentity central elements then
bound the support of each of them, without a normalizer assumption.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Subgroup MulAction Index
universe u v w
variable {G : Type v} [Group G] {C : Subgroup G} {Z : Type u} [CommGroup Z]

namespace Pairing
variable {R : Subgroup G} (a : Pairing C R) {X : Type w} [MulAction G X]
include a

theorem transport {x y : X} (h : y ∈ orbit G x) :
    (stabilizer G y).subgroupOf C ≤ (stabilizer G x).subgroupOf C := by
  obtain ⟨g,rfl⟩ := h
  intro z m
  have b : z.val • g • x = g • x := m
  have u := Subgroup.mem_center_iff.mp (a.central z.property) g
  rw [←mul_smul,←u,mul_smul] at b
  exact smul_left_cancel g b

theorem two : Two C := by
  intro g h
  apply Subgroup.mem_center_iff.mpr
  intro k
  exact Subtype.ext (Subgroup.mem_center_iff.mp (a.central ⁅g,h⁆.property) _)

variable [Finite G] [Finite X]

theorem moved {r k m : ℕ} (e : Nat.card R * r^2 ≤ Nat.card G)
    (q : Fusion.Counts C X k m) {x : X} (u : stabilizer C x ≠ ⊤) :
    Nat.card C * r ≤ m := by
  obtain ⟨Z,_,_,c,⟨χ,y,l⟩,n⟩ := Index.find a.two x u
  have nz : χ ≠ 1 := n
  let H := stabilizer C y
  have v : H ≠ ⊤ := by
    intro t
    apply nz
    exact MonoidHom.ext fun z => l (show z ∈ H from t.ge (mem_top z))
  have same (z : X) (h : z ∈ orbit G y) : stabilizer C z = H :=
    le_antisymm (a.transport h) (a.transport (mem_orbit_symm.mp h))
  have b := q.mass v (orbit G y) same
  have j : r * H.index ≤ (stabilizer G y).index :=
    a.orbit_bound e (stabilizer G y) c nz l
  apply le_trans _ b
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G y),←Subgroup.index_eq_card]
  apply le_trans _ (Nat.mul_le_mul_right _ j)
  rw [mul_assoc,H.index_mul_card,mul_comm]

theorem degree {r : ℕ} (e : Nat.card R * r^2 ≤ Nat.card G)
    {x : X} {u : C} (n : u • x ≠ x)
    (f : ∀ z : C, z ≠ 1 → ∃ b : X ≃ X, ∀ y : X, b (u • y) = z • b y) :
    Nat.card C * r ≤ Nat.card X := by
  obtain ⟨k,m,t,q⟩ := Fusion.counts u f
  have l : stabilizer C x ≠ ⊤ := fun h => n (show u ∈ stabilizer C x from h.ge (mem_top u))
  exact (a.moved e q l).trans ((Nat.le_add_left m k).trans_eq t)

end Pairing

end QIso.Supplement.Unital
