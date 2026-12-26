import Supplement.Index.Least

/-!
# Passing the degree through a section

Restrict a faithful action to a subgroup mapping onto the desired
quotient. If a subgroup of minimum index still maps onto the quotient,
repeat with this smaller group. No transitivity of the kernel or of
its orbits is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Sections
open Module Subgroup Overlap
universe u v w
variable {G : Type v} [Group G] {T : Type w} [Group T]

theorem degree {G : Type v} [Group G] [Finite G] [Nontrivial T] {X : Type u} [Finite X]
    (ρ : G →* Equiv.Perm X) (faith : Function.Injective ρ)
    (f : G →* T) (onto : Function.Surjective f) : leastIndex T ≤ Nat.card X := by
  letI := onto.nontrivial
  letI := Fintype.ofFinite X
  obtain ⟨H,ne,c⟩ := attained G
  by_cases t : H.map f = ⊤
  · have surj : Function.Surjective (f.comp H.subtype) := by
      intro x
      obtain ⟨y,hy,rfl⟩ := mem_map.mp (show x ∈ H.map f by rw [t]; trivial)
      exact ⟨⟨y,hy⟩,rfl⟩
    have smaller : Nat.card H < Nat.card G := by
      have h : 2 ≤ H.index := by rw [c]; exact leastIndex_two G
      have b := Nat.mul_le_mul_right (Nat.card H) h
      rw [index_mul_card] at b
      have := Nat.card_pos (α := H)
      omega
    exact degree (ρ.comp H.subtype) (faith.comp H.subtype_injective) (f.comp H.subtype) surj
  have d := Nat.le_of_dvd (show 0 < H.index by rw [c]; exact leastIndex_pos G)
    (H.index_map_dvd onto)
  rw [c] at d
  exact (leastIndex_le t).trans (d.trans ((leastIndex_action ρ faith).trans_eq
    Nat.card_eq_fintype_card.symm))
termination_by Nat.card G
decreasing_by exact smaller

def Occurs (T : Type w) [Group T] (G : Type v) [Group G] : Prop :=
  ∃ (H : Subgroup G) (f : H →* T), Function.Surjective f

theorem Occurs.le [Finite G] [IsSimpleGroup G] [Nontrivial T] (h : Occurs T G) :
    leastIndex T ≤ leastIndex G := by
  obtain ⟨X,_,π,i,b⟩ := Index.least G
  obtain ⟨H,f,t⟩ := h
  exact (degree (π.comp H.subtype) (i.comp H.subtype_injective) f t).trans_eq b

end QIso.Supplement.Sections
