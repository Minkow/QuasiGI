import Supplement.AutomorphismCounts
import Supplement.Index.Find

/-!
# Characters of the commutator pairing

Every translation outside R pairs onto the full central subgroup C.
After applying a nontrivial character of C the radical lies in R.
One may take R = C for the unitary translation groups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Subgroup MulAction Index
universe u v w
variable {G : Type v} [Group G] {C : Subgroup G} {Z : Type u} [CommGroup Z]

structure Pairing (C : Subgroup G) (R : Subgroup G := C) : Prop where
  central : C ≤ center G
  inside : ∀ x y : G, ⁅x,y⁆ ∈ C
  onto : ∀ {g : G}, g ∉ R → ∀ z ∈ C, ∃ h : G, ⁅h,g⁆ = z

namespace Pairing
variable {R : Subgroup G} (a : Pairing C R)

def bracket (x y : G) : C := ⟨⁅x,y⁆,a.inside x y⟩

theorem first (x y z : G) :
    a.bracket (x*y) z = a.bracket x z * a.bracket y z := by
  apply Subtype.ext
  change ⁅x*y,z⁆ = ⁅x,z⁆ * ⁅y,z⁆
  have r : Commute x ⁅y,z⁆ := Subgroup.mem_center_iff.mp (a.central (a.inside y z)) _
  rw [Subgroup.mem_center_iff.mp (a.central (a.inside y z)) ⁅x,z⁆]
  conv_rhs => lhs; rw [←r.mul_inv_cancel]
  simp only [commutatorElement_def]
  group

theorem second (x y z : G) :
    a.bracket x (y*z) = a.bracket x y * a.bracket x z := by
  apply Subtype.ext
  change ⁅x,y*z⁆ = ⁅x,y⁆ * ⁅x,z⁆
  have r : Commute y ⁅x,z⁆ := Subgroup.mem_center_iff.mp (a.central (a.inside x z)) _
  conv_rhs => rhs; rw [←r.mul_inv_cancel]
  simp only [commutatorElement_def]
  group

def form (χ : C →* Z) : G →* (G →* Z) where
  toFun x := {
    toFun := fun y => χ (a.bracket y x)
    map_one' := by
      have b : a.bracket 1 x = 1 := Subtype.ext
        (commutatorElement_eq_one_iff_mul_comm.mpr ((one_mul x).trans (mul_one x).symm))
      rw [b,map_one]
    map_mul' y z := by rw [a.first,map_mul] }
  map_one' := by
    apply MonoidHom.ext
    intro x
    have b : a.bracket x 1 = 1 := Subtype.ext
      (commutatorElement_eq_one_iff_mul_comm.mpr ((mul_one x).trans (one_mul x).symm))
    change χ (a.bracket x 1) = 1
    rw [b,map_one]
  map_mul' := by
    intro x y
    apply MonoidHom.ext
    intro z
    change χ (a.bracket z (x*y)) = χ (a.bracket z x) * χ (a.bracket z y)
    rw [a.second,map_mul]

theorem radical {χ : C →* Z} (n : χ ≠ 1) : (a.form χ).ker ≤ R := by
  intro g h
  by_contra m
  apply n
  apply MonoidHom.ext
  intro z
  obtain ⟨x,e⟩ := a.onto m z.val z.property
  have u : a.bracket x g = z := Subtype.ext e
  have b : χ (a.bracket x g) = 1 := DFunLike.congr_fun (MonoidHom.mem_ker.mp h) x
  rwa [u] at b

/-- The central subgroup used to enlarge H may be independent of the
commutator subgroup on which the character is defined. -/
theorem isotropic_over (H : Subgroup G) {L : Subgroup G} (l₀ : L ≤ center G) {χ : C →* Z} (m : H.subgroupOf C ≤ χ.ker)
    {g : G} (h : g ∈ H ⊔ L) : H ⊔ L ≤ (a.form χ g).ker := by
  have z (x y : G) (u : y ∈ L) : a.form χ y x = 1 := by
    have w : a.bracket x y = 1 :=
      Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (l₀ u) x))
    change χ (a.bracket x y) = 1
    rw [w,map_one]
  apply sup_le
  · intro x k
    let l := ((MonoidHom.eval x).comp (a.form χ))
    have d : H ⊔ L ≤ l.ker := by
      apply sup_le
      · intro y r
        apply m (show a.bracket x y ∈ H.subgroupOf C from
          H.mul_mem (H.mul_mem (H.mul_mem k r) (H.inv_mem k)) (H.inv_mem r))
      exact fun y u => z x y u
    exact d h
  intro x k
  have w : a.bracket x g = 1 :=
    Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (l₀ k) g).symm)
  rw [MonoidHom.mem_ker]
  change χ (a.bracket x g) = 1
  rw [w,map_one]

theorem isotropic (H : Subgroup G) {χ : C →* Z} (m : H.subgroupOf C ≤ χ.ker)
    {g : G} (h : g ∈ H ⊔ C) : H ⊔ C ≤ (a.form χ g).ker :=
  a.isotropic_over H a.central m h

end Pairing

end QIso.Supplement.Unital
