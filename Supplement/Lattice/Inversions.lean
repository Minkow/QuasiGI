import Supplement.Lattice.Word
import Supplement.Lattice.Height

/-!
# Inversion sets

The inversion set of an inverse word records the positive system
of the original word. There are at most two choices per positive
root. This count needs no order formula for a Weyl group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Form
variable (P : Form I)

variable [Finite I]

def roots : Finset (Vector I) := (show {z | P.Root z}.Finite from
  Set.finite_coe_iff.mp (inferInstanceAs (Finite {z // P.Root z}))).toFinset

@[simp] theorem mem_roots {x : Vector I} : x ∈ P.roots ↔ P.Root x :=
  Set.Finite.mem_toFinset _

def positiveRoots := P.roots.filter fun x => 0 ≤ x

@[simp] theorem mem_positiveRoots {x : Vector I} : x ∈ P.positiveRoots ↔ P.Pos x := by
  rw [positiveRoots,mem_filter,P.mem_roots]; rfl

def invs (l : List I) := P.positiveRoots.filter fun x => P.Pos (-(P.word l x))

@[simp] theorem mem_invs {x : Vector I} {l : List I} :
    x ∈ P.invs l ↔ P.Pos x ∧ P.Pos (-(P.word l x)) := by
  rw [invs,mem_filter,mem_positiveRoots]

theorem invs_subset (l : List I) : P.invs l ⊆ P.positiveRoots := filter_subset _ _

theorem maximum : ∃ l, ∀ t, (P.invs t).card ≤ (P.invs l).card := by
  let S := P.positiveRoots.powerset.filter fun s => ∃ t, P.invs t = s
  have m : ∀ t, P.invs t ∈ S := fun t =>
    mem_filter.mpr ⟨mem_powerset.mpr (P.invs_subset t),t,rfl⟩
  obtain ⟨s,h,e⟩ := exists_max_image S Finset.card ⟨_,m []⟩
  obtain ⟨l,rfl⟩ := (mem_filter.mp h).2
  exact ⟨l,fun t => e _ (m t)⟩

omit [Finite I] in
theorem reflect_injective (i : I) : Function.Injective (P.reflect i) :=
  Function.LeftInverse.injective (P.reflect_twice i)

theorem increase (o : P.Obtuse) {l : List I} {i : I} (h : P.Pos (P.word l (simple i))) :
    (P.invs l).card < (P.invs (l++[i])).card := by
  letI := Fintype.ofFinite I
  rw [←card_image_of_injective (P.invs l) (P.reflect_injective i)]
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨y,m,rfl⟩ := mem_image.mp hx
    obtain ⟨b,c⟩ := P.mem_invs.mp m
    have n : y ≠ simple i := by rintro rfl; exact h.exclusive c
    refine P.mem_invs.mpr ⟨b.reflected o n,?_⟩
    rwa [word_append,word_cons,word_nil,reflect_twice]
  intro t
  have b : simple i ∈ P.invs (l++[i]) := by
    refine P.mem_invs.mpr ⟨P.simple_pos i,?_⟩
    rwa [word_append,word_cons,word_nil,reflect_self,map_neg,neg_neg]
  obtain ⟨x,m,e⟩ := mem_image.mp (t b)
  have a := congrArg (P.reflect i) e
  rw [reflect_twice,reflect_self] at a
  exact (P.simple_pos i).exclusive (a ▸ (P.mem_invs.mp m).1)

end Form

end QIso.Supplement.SimplyLaced
