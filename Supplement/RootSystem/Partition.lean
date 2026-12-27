import Supplement.RootSystem.Block

/-!
# Separating two classes of roots in a product

Split an upper set by any predicate. At each minimum-height
step put the omitted group on the left or the right as needed.
Neither class has to be closed.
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
variable [Finite G] {B L : Subgroup G}

theorem partition {S : Finset R} (u : D.Upper S)
    (b : ∀ x ∈ S, D.A x ≤ B ∨ D.A x ≤ L) {g : G} (m : g ∈ D.block S) :
    ∃ a ∈ B, ∃ c ∈ L, a*c = g := by
  by_cases z : S.Nonempty
  · obtain ⟨x,t,k⟩ := Finset.exists_min_image S D.ht z
    have a := D.normal_tail u t
    have v : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem t
    have m' : ∀ y ∈ S.erase x, D.A y ≤ B ∨ D.A y ≤ L :=
      fun y e => b y (Finset.mem_of_mem_erase e)
    rw [D.remove t] at m
    rcases b x t with h|h
    · obtain ⟨d,j,y,r,rfl⟩ := sup_factors a m
      obtain ⟨p,e,n,l,rfl⟩ := partition (D.tail u k) m' r
      exact ⟨d*p,B.mul_mem (h j) e,n,l,mul_assoc _ _ _⟩
    obtain ⟨d,j,y,r,e⟩ := sup_factors a (inv_mem m)
    obtain ⟨p,l,n,q,f⟩ := partition (D.tail u k) m' ((D.block (S.erase x)).inv_mem r)
    refine ⟨p,l,n*d⁻¹,L.mul_mem q (L.inv_mem (h j)),?_⟩
    rw [←mul_assoc,f,←mul_inv_rev,e,inv_inv]
  rw [Finset.not_nonempty_iff_eq_empty.mp z,D.block_empty,mem_bot] at m
  exact ⟨1,one_mem _,1,one_mem _,by rw [m,one_mul]⟩
termination_by S.card

end Chart

end QIso.Supplement.RootSystem
