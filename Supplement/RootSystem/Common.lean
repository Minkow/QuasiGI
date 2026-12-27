import Supplement.RootSystem.Partition

/-!
# Intersecting compatible subgroups

A subgroup separates the given roots if each root group
lies either in it or in a fixed disjoint subgroup. Among
an upper set, keep just those groups lying in every such
subgroup that contains the target.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

namespace Chart
variable (D : Chart P R)
def Separates (B : Subgroup G) : Prop :=
  ∃ L : Subgroup G, B ⊓ L = ⊥ ∧ ∀ x, D.A x ≤ B ∨ D.A x ≤ L

def hull (H : Subgroup G) : Subgroup G := ⨅ B, ⨅ (_ : D.Separates B ∧ H ≤ B), B

variable {B H L : Subgroup G} {x : R} {S : Finset R}

theorem hull_le (a : D.Separates B) (h : H ≤ B) : D.hull H ≤ B :=
  iInf₂_le B ⟨a,h⟩

theorem le_hull : H ≤ D.hull H := le_iInf₂ fun _ e => e.2

variable [Finite G]

theorem discard (u : D.Upper S) (a : D.Separates B) (n : ¬D.A x ≤ B) :
    D.block S ⊓ B ≤ D.block (S.erase x) := by
  obtain ⟨L,k,s⟩ := a
  have t : ∀ r ∈ S, D.A r ≤ D.block (S.erase x) ⊓ B ∨ D.A r ≤ L := by
    intro r m
    rcases s r with e|e
    · exact Or.inl (le_inf (D.in_block (Finset.mem_erase.mpr ⟨fun h => n (h ▸ e),m⟩)) e)
    exact Or.inr e
  rintro g ⟨j,h⟩
  obtain ⟨p,v,r,w,rfl⟩ := D.partition u t j
  have e : r ∈ B ⊓ L := ⟨(B.mul_mem_cancel_left v.2).mp h,w⟩
  rw [k,mem_bot] at e
  rw [e,mul_one]
  exact v.1

theorem erase (u : D.Upper S) (a : ¬D.A x ≤ D.hull H) :
    D.block S ⊓ D.hull H ≤ D.block (S.erase x) := by
  by_contra n
  apply a
  refine le_iInf₂ fun B m => ?_
  by_contra z
  apply n
  apply (inf_le_inf_left _ (D.hull_le m.1 m.2)).trans
  exact D.discard u m.1 z

theorem common {S : Finset R} (u : D.Upper S)
    (a : ∀ x ∈ S, D.A x ≤ D.hull H → D.A x ≤ L) :
    D.block S ⊓ D.hull H ≤ L := by
  by_cases z : S.Nonempty
  · obtain ⟨x,t,k⟩ := Finset.exists_min_image S D.ht z
    have v : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem t
    have h : D.block (S.erase x) ⊓ D.hull H ≤ L :=
      common (D.tail u k) (fun y m => a y (Finset.mem_of_mem_erase m))
    by_cases e : D.A x ≤ D.hull H
    · rintro g ⟨m,b⟩
      rw [D.remove t] at m
      obtain ⟨p,j,r,c,rfl⟩ := sup_factors (D.normal_tail u t) m
      exact L.mul_mem (a x t e j) (h ⟨c,((D.hull H).mul_mem_cancel_left (e j)).mp b⟩)
    exact (le_inf (D.erase u e) inf_le_right).trans h
  rw [Finset.not_nonempty_iff_eq_empty.mp z,D.block_empty,bot_inf_eq]
  exact bot_le
termination_by S.card

theorem constrain (u : D.Upper S) (m : H ≤ D.block S)
    (a : ∀ x ∈ S, D.A x ≤ D.hull H → D.A x ≤ L) : H ≤ L :=
  (le_inf m D.le_hull).trans (D.common u a)

end Chart

end QIso.Supplement.RootSystem
