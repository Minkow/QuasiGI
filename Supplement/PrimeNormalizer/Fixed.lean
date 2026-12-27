import Supplement.PrimeNormalizer.Transfer

/-!
# Transport on a Sylow fixed set

An element moving two labels fixed by P can be corrected at its
target by Sylow conjugacy. The labels may be tuples.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {p q : ℕ} [Fact p.Prime]
variable {X : Type u} [MulAction G X]

def Fix (P : Subgroup G) (X : Type u) [MulAction G X] := fixedPoints P X

theorem fixed_iff {H : Subgroup G} {x : X} :
    x ∈ Fix H X ↔ H ≤ stabilizer G x :=
  ⟨fun h g m => mem_stabilizer_iff.mpr (h ⟨g,m⟩),
    fun h g => mem_stabilizer_iff.mp (h g.property)⟩

theorem moved_fix {H : Subgroup G} {x : X} (h : x ∈ Fix H X) (g : G) :
    g • x ∈ Fix (move g H) X := by
  rw [fixed_iff]
  rintro _ ⟨a,b,rfl⟩
  have m : a • x = x := h ⟨a,b⟩
  rw [mem_stabilizer_iff]
  change (g*a*g⁻¹) • (g • x) = _
  rw [mul_smul,inv_smul_smul,mul_smul,m]

theorem keeps {H : Subgroup G} {x : X} (h : x ∈ Fix H X) {g : G}
    (t : g ∈ H.normalizer) : g • x ∈ Fix H X := by
  have a := moved_fix h g
  rwa [move_iff.mpr t] at a

theorem align [Finite G] (P : Sylow p G) {x y : X} (a : x ∈ Fix P.toSubgroup X) (b : y ∈ Fix P.toSubgroup X)
    {g : G} (e : g • x = y) : ∃ t ∈ (P : Subgroup G).normalizer, t • x = y := by
  have u : (g • P : Sylow p G).toSubgroup ≤ stabilizer G y := by
    rw [←e]
    exact fixed_iff.mp (moved_fix a g)
  obtain ⟨k,h⟩ := exists_smul_eq (stabilizer G y) ((g • P).subtype u)
    (P.subtype (fixed_iff.mp b))
  simp_rw [Sylow.smul_subtype,Subgroup.smul_def,smul_smul] at h
  exact ⟨k.val*g,Sylow.smul_eq_iff_mem_normalizer.mp (Sylow.subtype_injective h),
    by rw [mul_smul,e]; exact mem_stabilizer_iff.mp k.property⟩

end QIso.Supplement.Witt
