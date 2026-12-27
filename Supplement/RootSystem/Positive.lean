import Supplement.RootSystem.Block

/-!
# A prime-power subgroup with a product bound

The index of a positive root records which pair of opposite
groups is being used. Descent transports its order to one
of the parameter fields.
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

theorem size [∀ i, Finite (K i)] (r : R) :
    ∃ i, Nat.card (D.A r) = Nat.card (K i) := by
  refine D.reduce (m := fun x => ∃ i, Nat.card (D.A x) = Nat.card (K i)) ?_ ?_ r
  · intro i
    exact ⟨i,by rw [D.plus]; exact (P.axis i).pos_card⟩
  rintro x i n ⟨j,h⟩
  rw [←D.upper i x n,move_card] at h
  exact ⟨j,h⟩

variable [Fintype R]
abbrev U := D.block Finset.univ
abbrev rest (i : I) := D.block (Finset.univ.erase (D.base i))

theorem all : D.Upper Finset.univ := fun _ _ t _ => Finset.mem_univ t

theorem root (x : R) : D.A x ≤ D.U := D.in_block (Finset.mem_univ x)

theorem positive (i : I) : (P.axis i).pos ≤ D.U := (D.plus i).ge.trans (D.root _)

theorem rest_le (i : I) : D.rest i ≤ D.U := D.block_mono (Finset.erase_subset _ _)

theorem split (i : I) : D.U = (P.axis i).pos ⊔ D.rest i := by
  have h := D.remove (Finset.mem_univ (D.base i))
  rw [D.plus] at h
  exact h

variable [Finite G]

theorem plus_normal (i : I) : (P.axis i).pos ≤ (D.rest i).normalizer :=
  (D.plus _).ge.trans (D.normal_tail D.all (Finset.mem_univ _))

theorem factor (i : I) {g : G} (h : g ∈ D.U) :
    ∃ t : K i, ∃ y ∈ D.rest i, (P.axis i).X t * y = g := by
  rw [D.split i] at h
  obtain ⟨_,⟨a,rfl⟩,k⟩ := sup_factors (D.plus_normal i) h
  exact ⟨a,k⟩

variable [∀ i, Finite (K i)] (p : ℕ) [∀ i, CharP (K i) p]

omit [Fintype R] in
theorem count {S : Finset R} (a : D.Upper S) :
    IsPGroup p (D.block S) ∧ Nat.card (D.block S) ≤ ∏ x ∈ S, Nat.card (D.A x) := by
  by_cases m : S.Nonempty
  · obtain ⟨x,h,b⟩ := Finset.exists_min_image S D.ht m
    have k := D.normal_tail a h
    obtain ⟨i,t⟩ := D.size x
    obtain ⟨_,_,e⟩ := Recognition.field_power (K := K i) p
    have l : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem h
    obtain ⟨u,f⟩ := count (D.tail a b)
    rw [D.remove h,←Finset.mul_prod_erase _ _ h]
    exact ⟨(IsPGroup.of_card (t.trans e)).to_sup_of_normal_right' u k,
      (sup_count k).trans (Nat.mul_le_mul_left _ f)⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp m,D.block_empty]
  exact ⟨IsPGroup.of_card (n := 0) (by simp),by simp⟩
termination_by S.card

theorem primary : IsPGroup p D.U := (D.count p D.all).1

include p in
theorem order : Nat.card D.U ≤ ∏ x, Nat.card (D.A x) := by
  exact (D.count p D.all).2

end Chart

end QIso.Supplement.RootSystem
