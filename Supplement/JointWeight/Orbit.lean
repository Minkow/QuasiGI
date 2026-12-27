import Supplement.JointWeight.Bounds

/-!
# Separate the two parts of a single orbit

The kernel orbit and the image of the point stabilizer divide
one orbit size between them. This removes the additive four in
the simple-product bound.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

universe v w t
open Axes
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)] {G : Type w} [Group G]
  {α : Type t} (ρ : G →* Perm α) (π : G →* (∀ i, T i))

/-- Orbit–stabilizer at two successive levels. No transitivity or
normality of the point stabilizer is needed. -/
theorem orbit_product (onto : Function.Surjective π) (x : α) :
    Nat.card ↥((partition ρ π).Fibre (cell ρ π x)) * ((fixed ρ x).map π).index =
      (fixed ρ x).index := by
  let F := fixed ρ x
  let U := (F.map π).comap π
  letI := MulAction.compHom α (ρ.comp U.subtype)
  have le : F ≤ U := fun g hg => show π g ∈ F.map π from mem_map_of_mem _ hg
  have orb : (partition ρ π).Fibre (cell ρ π x) = MulAction.orbit U x := by
    ext y
    change (partition ρ π).q y = (partition ρ π).q x ↔ ∃ g : U, ρ g.val x = y
    rw [eq_comm,Cells.same]
    constructor
    · rintro ⟨g,hg,rfl⟩
      have h : π g ∈ F.map π := by rw [MonoidHom.mem_ker.mp hg]; exact one_mem _
      exact ⟨⟨g,h⟩,rfl⟩
    rintro ⟨g,rfl⟩
    obtain ⟨h,hf,e⟩ := mem_map.mp (show π g.val ∈ F.map π from g.property)
    have hx : ρ h x = x := hf
    refine ⟨g.val*h⁻¹,?_,?_⟩
    · rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
    rw [map_mul,map_inv,Perm.mul_apply,show (ρ h)⁻¹ x = x from
      (congrArg ((ρ h)⁻¹ : Perm α) hx).symm.trans (Perm.inv_apply_self _ _)]
  have card : Nat.card ↥((partition ρ π).Fibre (cell ρ π x)) = F.relIndex U := by
    rw [orb,Nat.card_congr (MulAction.orbitEquivQuotientStabilizer U x),←index_eq_card]
    rfl
  have ind : U.index = (F.map π).index := index_comap_of_surjective _ onto
  exact (congrArg₂ (· * ·) card ind.symm).trans (relIndex_mul_index le)

variable [Finite G] [Finite α] [LinearOrder I] [∀ i, IsSimpleGroup (T i)]
  [IsSolvable π.ker] {c : ℝ}

theorem retained_in_orbit (onto : Function.Surjective π) (linear : LinearEstimate.{u,v,t} T c)
    (hc : 0 ≤ c) (nonab : ∀ i, Nonabelian (T i)) (g : I → G)
    (det : ∀ i, Detects (line π i) (coord π i) (g i)) (x : α) (S : Finset I)
    (sub : ∀ i ∈ S, Contained ((fixed ρ x).map π) i) (moved : ∀ i ∈ S, ρ (g i) x ≠ x) :
    indexSum T S ≤ c * lg (Nat.card ↥((partition ρ π).Fibre (cell ρ π x))) := by
  let P := partition ρ π
  let b := cell ρ π x
  let K := P.stabilizer b
  let H := π.ker.subgroupOf K
  letI : Nonempty α := ⟨x⟩
  letI : Nonempty ↥(P.Fibre b) := P.one_fibre b
  let e : H ≃* π.ker := Subgroup.subgroupOfEquivOfLe (show π.ker ≤ K from
    (Cells.inside _ _).trans (P.kernel_le b))
  letI : IsSolvable H := solvable_of_solvable_injective (f := e.toMonoidHom) e.injective
  have le (i) (hi : i ∈ S) : line π i ≤ K := retained_line ρ π x i (sub i hi)
  have joint := retained π onto S le
  have zero (i) (_ : i ∈ S) : H ≤ (restrict (coord π) K i).ker := by
    intro k hk
    change π k.val i = 1
    rw [MonoidHom.mem_ker.mp (show k.val ∈ π.ker from hk),Pi.one_apply]
  have acts (i) (hi : i ∈ S) : (P.localAction b).ker ≤ (restrict (coord π) K i).ker := by
    by_contra bad
    have hk := le i hi (det i).1
    exact moved i hi (P.fixpoint hk
      ((det i).2.2 K (le i hi) _ (inferInstance : (P.localAction b).ker.Normal) bad hk))
  exact transitive_bound linear hc nonab joint (orbit_transitive ρ π x) zero acts

variable [Fintype I] [∀ i, Finite (T i)]

/-- Missing coordinates are paid for by the number of blocks
in one orbit. Retained coordinates use only the size of a block. -/
theorem point (onto : Function.Surjective π) (linear : LinearEstimate.{u,v,t} T c)
    (hc : 0 ≤ c) (nonab : ∀ i, Nonabelian (T i)) (g : I → G)
    (det : ∀ i, Detects (line π i) (coord π i) (g i)) (x : α) :
    indexSum T (univ.filter fun i => ρ (g i) x ≠ x) ≤
      2 * lg (fixed ρ x).index +
      (c-2) * lg (Nat.card ↥((partition ρ π).Fibre (cell ρ π x))) := by
  let H := (fixed ρ x).map π
  let S := univ.filter fun i => ρ (g i) x ≠ x
  let p := Contained H
  have keep := retained_in_orbit ρ π onto linear hc nonab g det x (S.filter p)
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)
  have le : S.filter (fun i => ¬ p i) ⊆ univ.filter (fun i => ¬ p i) :=
    filter_subset_filter _ (subset_univ S)
  have miss : indexSum T (S.filter (fun i => ¬ p i)) ≤ 2 * lg H.index :=
    (indexSum_mono le).trans (missing H nonab)
  haveI : Nonempty ↥((partition ρ π).Fibre (cell ρ π x)) := ⟨⟨x,rfl⟩⟩
  have eq := congrArg lg (orbit_product ρ π onto x)
  rw [lg_mul Nat.card_pos (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)] at eq
  change indexSum T S ≤ _
  rw [indexSum_split S p]
  apply (add_le_add keep miss).trans
  rw [←eq]
  change _ + 2 * lg H.index ≤ 2 * (_ + lg H.index) + _
  exact le_of_eq (by ring)

end QIso.Supplement.JointWeight
