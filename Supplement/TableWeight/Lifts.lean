import Quasigroup.PerfectResidue
import Quasigroup.OrbitCharge
import Supplement.TableWeight.Fixed

/-!
# Lift a retained coordinate inside the point stabilizer

Use the same finite derived depth in the coordinate preimage and
in its intersection with the stabilizer. A nonabelian simple image
survives every derived step. Normality of the intersection is not
needed. A soluble kernel matters only when an entire coordinate
disappears upon restriction to an orbit.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Equiv Subgroup Diagonal Overlap Overlap.Axes Separation
universe u v w t
variable {G : Type w} [Group G]

/-- A fixed depth sufficient for every finite subgroup of G. -/
def lastPart (G : Type w) [Group G] : Subgroup G :=
  derived ⊤ (Nat.card G)

theorem under_lift {C : Type v} [Group C] [IsSimpleGroup C]
    (f : G →* C) (h : Nonabelian C) (K : Subgroup G) (full : K.map f = ⊤) :
    ∃ g ∈ lastPart G, g ≠ 1 ∧ g ∈ K := by
  have perfectC : Perfect (⊤ : Subgroup C) := Diagonal.perfect h
  have onto : (derived K (Nat.card G)).map f = ⊤ := by
    rw [Separation.projection,full,perfectC.stays]
  obtain ⟨y,ne⟩ := exists_ne (1 : C)
  obtain ⟨g,hg,eq⟩ := mem_map.mp (show y ∈ (derived K (Nat.card G)).map f by rw [onto]; trivial)
  have down (b : ℕ) : derived K b ≤ K := by
    induction b with
    | zero => exact le_rfl
    | succ b ih => exact (commutator_le_self _).trans ih
  exact ⟨g,derived_mono le_top _ hg,fun e => ne (by rw [←eq,e,map_one]),down _ hg⟩

variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)] {α : Type t}
    (ρ : G →* Perm α) (π : G →* (∀ i, T i))

def points [Fintype α] (i : I) := marks (ρ.comp (line π i).subtype) (lastPart ↥(line π i))

variable [∀ i, IsSimpleGroup (T i)]

theorem half_axis [Fintype α] (P : Table α) (faithful : Function.Injective ρ)
    (acts : ∀ g, P.Iso P (ρ g)) (onto : Function.Surjective π)
    (i : I) (nonab : Nonabelian (T i)) :
    Fintype.card α ≤ 2 * (points ρ π i).card := by
  apply half P (ρ.comp (line π i).subtype) (lastPart ↥(line π i))
    (faithful.comp (line π i).subtype_injective) (fun g => acts g.val)
  obtain ⟨g,hg,ne,_⟩ := under_lift _ nonab ⊤
    (map_top_of_surjective _ (axis_surj π onto i))
  exact ⟨g,hg,ne⟩

theorem retained_axis [LinearOrder I] [Fintype α] (P : Table α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g))
    (i : I) (nonab : Nonabelian (T i)) (x : α)
    (moves : x ∈ points ρ π i) (keep : Contained ((fixed ρ x).map π) i) :
    3 * Fintype.card α ≤ 4 * (points ρ π i).card := by
  let K := (fixed ρ x).subgroupOf (line π i)
  have full : K.map ((coord π i).comp (line π i).subtype) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨g,hg,eq⟩ := mem_map.mp (keep y)
    have m : g ∈ line π i := (member _ _ _).mpr (fun j hj => by
      rw [eq,Pi.mulSingle_eq_of_ne hj])
    exact ⟨⟨g,m⟩,hg,show π g i = y by rw [eq,Pi.mulSingle_eq_same]⟩
  exact three_quarters P _ _ (faithful.comp (line π i).subtype_injective)
    (fun g => acts g.val) moves (under_lift _ nonab _ full)

theorem hidden [Finite G] [IsSolvable π.ker] (onto : Function.Surjective π)
    (i : I) (nonab : Nonabelian (T i)) {K : Subgroup G} (le : line π i ≤ K)
    (N : Subgroup K) [N.Normal]
    (visible : ¬ N ≤ ((coord π i).comp K.subtype).ker) :
    lastPart ↥(line π i) ≤ N.comap (Subgroup.inclusion le) := by
  let f := (coord π i).comp (line π i).subtype
  have sub : f.ker ≤ π.ker.subgroupOf (line π i) := by
    intro g hg
    change π g.val = 1
    ext j
    by_cases e : j = i
    · subst j
      exact MonoidHom.mem_ker.mp hg
    exact (member _ _ _).mp g.property j e
  let k := (line π i).subtype.comp f.ker.subtype
  haveI : IsSolvable f.ker := solvable_of_solvable_injective
    (f := k.codRestrict π.ker (fun g => sub g.property))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : π.ker => x.val) e)))
  exact residue_le f (shared_image nonab (axis_surj π onto i) le N visible)
    ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self)

end QIso.Supplement.TableWeight
