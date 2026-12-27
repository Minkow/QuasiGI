import Supplement.SimpleOrders.Models

/-!
# Restrict a simple central image to the derived group

For H' ≤ S ≤ H and a nonabelian simple quotient of S with
central kernel, H' has the same quotient with central kernel.
No perfectness of S or equality between S and H' is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.StandardSocles
open Subgroup Diagonal SimpleOrders
universe u

variable {G T : Type u} [Group G] [Group T] [IsSimpleGroup T]

theorem restrict_image (na : Nonabelian T) {H S : Subgroup G}
    (lower : ⁅H,H⁆ ≤ S) (upper : S ≤ H)
    (π : S →* T) (onto : Function.Surjective π) (c : π.ker ≤ center S) :
    let f := π.comp (inclusion lower)
    Function.Surjective f ∧ f.ker ≤ center (Derived H) := by
  constructor
  · intro t
    obtain ⟨a,rfl⟩ := (lift_simple na S π onto c).2 t
    exact ⟨⟨a.val,commutator_mono upper upper a.property⟩,rfl⟩
  intro z hz
  have m : inclusion lower z ∈ center S := c (show inclusion lower z ∈ π.ker from hz)
  apply mem_center_iff.mpr
  intro y
  apply inclusion_injective lower
  rw [map_mul,map_mul]
  exact mem_center_iff.mp m (inclusion lower y)

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {H S : Subgroup (V ≃ₗ[K] V)}

/-- Intersect a full linear or isometry group with the kernel of
the determinant character. The dimension and field size are free. -/
def special (H : Subgroup (V ≃ₗ[K] V)) : Subgroup (V ≃ₗ[K] V) := H ⊓ LinearEquiv.det.ker

theorem derived_special (H : Subgroup (V ≃ₗ[K] V)) : ⁅H,H⁆ ≤ special H := by
  refine le_inf (commutator_le_self H) (commutator_le.mpr ?_)
  intro x _ y _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]

theorem special_iff (H : Subgroup (V ≃ₗ[K] V)) (x : V ≃ₗ[K] V) :
    x ∈ special H ↔ x ∈ H ∧ LinearMap.det x.toLinearMap = 1 := by
  rw [special,mem_inf,MonoidHom.mem_ker,←LinearEquiv.coe_det]
  exact and_congr_right' ⟨fun h => by rw [h,Units.val_one],fun h => Units.ext h⟩

variable [Finite K] [Finite V]

theorem of_interval (na : Nonabelian T) (m : MatrixModel H) (lower : ⁅H,H⁆ ≤ S) (upper : S ≤ H)
    (π : S →* T) (onto : Function.Surjective π) (c : π.ker ≤ center S) :
    MatrixSource T := by
  have r := restrict_image na lower upper π onto c
  exact ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    H,m,π.comp (inclusion lower),r.1,r.2⟩

theorem of_quotient (na : Nonabelian T) (m : MatrixModel H) (lower : ⁅H,H⁆ ≤ S)
    (upper : S ≤ H) (e : T ≃* (S ⧸ center S)) : MatrixSource T := by
  let f := QuotientGroup.mk' (center S)
  apply of_interval na m lower upper (e.symm.toMonoidHom.comp f)
    (e.symm.surjective.comp (QuotientGroup.mk'_surjective _))
  intro g hg
  have h : e.symm (f g) = 1 := MonoidHom.mem_ker.mp hg
  exact (QuotientGroup.eq_one_iff g).mp (e.symm.injective (h.trans (map_one e.symm).symm))

end QIso.Supplement.StandardSocles
