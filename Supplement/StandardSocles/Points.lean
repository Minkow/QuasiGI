import Supplement.StandardSocles.Interval
import Supplement.Recognition.PointAction
import Supplement.ProjectiveLines

/-!
# Take projective images on the actual one-dimensional subspaces

The kernel of the action consists of the scalar maps in the
acting group. There is no irreducibility or dimension hypothesis.
Taking the image and then the derived group is also allowed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.StandardSocles
open Equiv Submodule Recognition Subgroup Diagonal
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

abbrev Lines (K V : Type u) [Field K] [AddCommGroup V] [Module K V] :=
  Point K (fun _ : V => True)

def allPoints (S : Subgroup (V ≃ₗ[K] V)) : Admits S (fun _ : V => True) :=
  fun _ _ _ => trivial

def project (S : Subgroup (V ≃ₗ[K] V)) : S →* Perm (Lines K V) :=
  (allPoints S).action

abbrev Image (S : Subgroup (V ≃ₗ[K] V)) := ↥(project S).range

theorem scalar_kernel (S : Subgroup (V ≃ₗ[K] V)) (g : S) :
    project S g = 1 ↔ ∃ a : K, ∀ x, g.val x = a • x := by
  constructor
  · intro e
    apply scalar_of_lines K g.val.toLinearMap.toAddMonoidHom (fun c x => map_smul g.val c x)
    intro x
    by_cases z : x = 0
    · exact ⟨1,by rw [z,map_zero,smul_zero]⟩
    let X : Lines K V := Point.ofVec K z trivial
    have v : (allPoints S).send g X = X := DFunLike.congr_fun e X
    have t := (allPoints S).carries g X (Point.ofVec_mem K z trivial)
    rw [v] at t
    obtain ⟨a,h⟩ := mem_span_singleton.mp (show g.val x ∈ K ∙ x from t)
    exact ⟨a,h.symm⟩
  rintro ⟨a,ha⟩
  apply Equiv.ext
  intro X
  exact ((allPoints S).send g X).same X (g.val.map_ne_zero_iff.mpr X.nz)
    ((allPoints S).image g X) (by rw [ha]; exact X.line.smul_mem a X.mem)

def cover (S : Subgroup (V ≃ₗ[K] V)) : Recognition.Cover S (Image S) where
  π := (project S).rangeRestrict
  onto := (project S).rangeRestrict_surjective
  scalar g h := (scalar_kernel S g).mp (congrArg Subtype.val h)

variable {G T A : Type u} [Group G] [Group T] [Group A] {J : Subgroup G}

/-- The central projection from J induces a central projection
from the derived subgroup in the ambient group onto the commutator
subgroup of the target. -/
theorem image_derived (π : J →* A) (onto : Function.Surjective π)
    (central : π.ker ≤ center J) :
    ∃ f : Derived J →* ↥(_root_.commutator A), Function.Surjective f ∧
      f.ker ≤ center (Derived J) := by
  let i := inclusion (commutator_le_self J)
  have eq : i.range = _root_.commutator J := by
    apply Subgroup.map_injective J.subtype_injective
    rw [map_subtype_commutator,←MonoidHom.range_comp]
    exact range_subtype _
  let u := π.comp i
  have top : u.range = _root_.commutator A := by
    unfold u
    rw [MonoidHom.range_comp,eq,_root_.commutator_def,
      map_commutator,map_top_of_surjective _ onto]
    rfl
  let e := MulEquiv.subgroupCongr top
  let f := e.toMonoidHom.comp u.rangeRestrict
  refine ⟨f,e.surjective.comp u.rangeRestrict_surjective,?_⟩
  intro z hz
  have t : π (i z) = 1 := congrArg (fun y : _root_.commutator A => y.val)
    (show f z = 1 from MonoidHom.mem_ker.mp hz)
  have c := central (MonoidHom.mem_ker.mpr t)
  refine mem_center_iff.mpr (fun x => inclusion_injective (commutator_le_self J) ?_)
  rw [map_mul,map_mul]
  exact mem_center_iff.mp c (i x)

variable [IsSimpleGroup T]

theorem quotient_iso (na : Nonabelian T) (f : G →* A) (s : Function.Surjective f)
    (h : f.ker ≤ center G) (e : T ≃* A) : Nonempty (T ≃* G ⧸ center G) := by
  let q := e.symm.toMonoidHom.comp f
  have sur : Function.Surjective q := e.symm.surjective.comp s
  have k : q.ker ≤ center G := by
    intro z hz
    exact h (MonoidHom.mem_ker.mpr (e.symm.injective
      ((show e.symm (f z) = 1 from MonoidHom.mem_ker.mp hz).trans (map_one e.symm).symm)))
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective q sur).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (central_kernel na q sur k))⟩

theorem image_quotient (na : Nonabelian T) {S : Subgroup (V ≃ₗ[K] V)} (e : T ≃* Image S) :
    Nonempty (T ≃* S ⧸ center S) :=
  quotient_iso na (cover S).π (cover S).onto (cover S).central e

theorem derived_quotient (na : Nonabelian T) {S : Subgroup (V ≃ₗ[K] V)}
    (e : T ≃* ↥(_root_.commutator (Image S))) :
    Nonempty (T ≃* Projectivization S) := by
  obtain ⟨f,s,c⟩ := image_derived (cover S).π (cover S).onto (cover S).central
  exact quotient_iso na f s c e

end QIso.Supplement.StandardSocles
