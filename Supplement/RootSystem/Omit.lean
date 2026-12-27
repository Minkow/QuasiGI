import Supplement.RootSystem.Positive

/-!
# Omission of a simple group

A prime-power subgroup containing an opposite simple group
can intersect the positive group only in its complementary
factor. The proof uses the rank-one separation lemma in the
parameter field of that particular simple group.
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
variable (D : Chart P R) [Fintype R]

theorem rest_moved (i : I) : move (P.axis i).s (D.rest i) ≤ D.rest i := by
  apply D.move_block
  intro x h
  have n := (Finset.mem_erase.mp h).1
  rw [D.upper i x n]
  exact D.in_block (Finset.mem_erase.mpr ⟨D.off n,Finset.mem_univ _⟩)

variable [Finite G]

theorem rest_fixed (i : I) : move (P.axis i).s (D.rest i) = D.rest i :=
  move_iff.mpr (mem_normalizer_fintype fun _ h => D.rest_moved i (move_intro _ h))

theorem minus_normal (i : I) : (P.axis i).negRoot ≤ (D.rest i).normalizer := by
  have t := move_iff.mp (D.rest_fixed i)
  rw [←(P.axis i).swapped]
  rintro _ ⟨g,b,rfl⟩
  exact (D.rest i).normalizer.mul_mem
    ((D.rest i).normalizer.mul_mem t (D.plus_normal i b)) ((D.rest i).normalizer.inv_mem t)

variable [∀ i, Finite (K i)]

theorem omit_simple (p : ℕ) [∀ i, CharP (K i) p] (i : I) {V : Subgroup G}
    (h : IsPGroup p V) (k : (P.axis i).negRoot ≤ V) : D.U ⊓ V ≤ D.rest i := by
  let M := V ⊓ (D.rest i).normalizer
  let N := M ⊔ D.rest i
  have a : IsPGroup p M := h.to_inf_left
  have b : IsPGroup p N :=
    a.to_sup_of_normal_right' ((D.primary p).to_le (D.rest_le i)) inf_le_right
  have m : (P.axis i).negRoot ≤ N := (le_inf k (D.minus_normal i)).trans le_sup_left
  have d := (P.axis i).separate p b m
  rintro g ⟨u,v⟩
  obtain ⟨x,y,j,rfl⟩ := D.factor i u
  have c : (P.axis i).X x * y ∈ M :=
    ⟨v,mul_mem (D.plus_normal i ((P.axis i).X_mem x)) (le_normalizer j)⟩
  have f : (P.axis i).X x ∈ N :=
    (N.mul_mem_cancel_right (show y ∈ N from mem_sup_right j)).mp (mem_sup_left c)
  have z : (P.axis i).X x ∈ (P.axis i).pos ⊓ N := ⟨(P.axis i).X_mem x,f⟩
  rw [d,mem_bot] at z
  rwa [z,one_mul]

end Chart

end QIso.Supplement.RootSystem
