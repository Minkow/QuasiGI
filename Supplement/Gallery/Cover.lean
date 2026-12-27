import Supplement.Gallery.Cells

/-!
# A Bruhat cover by the twelve alternating galleries

Closure under a simple reflection suffices. At length six the
braid relation allows a word to start with either prescribed
reflection, so another step folds back into the cover.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

def atlas : Set G := {x | ∃ i j, j ≤ 6 ∧ x ∈ D.cell (C.word i j)}

omit [Finite G] in
theorem cap (i : Bool) : D.cell (C.word i 6) = D.cell C.longest := by
  cases i
  · have m := D.t_le D.braid
    apply Set.Subset.antisymm
    · apply D.refold
      simpa using D.on_right (D.contains C.longest) (D.B.inv_mem m)
    apply D.refold
    simpa using D.on_right (D.contains (C.word false 6)) m
  rfl

theorem fold (i : Bool) {j : ℕ} (k : j < 6) {x : G} (m : x ∈ D.cell (C.word i (j+1))) :
    C.turn i * x ∈ D.atlas := by
  rcases D.cross i m (Or.inr (D.descent i k)) with h|h
  · refine ⟨!i,j,k.le,?_⟩
    apply D.refold _ h
    rw [C.step,←mul_assoc]
    exact D.on_left (D.t_le (D.turn_square _)) (D.contains _)
  exact ⟨i,j+1,k,h⟩

theorem extend (i : Bool) {j : ℕ} (k : j < 6) {x : G} (m : x ∈ D.cell (C.word (!i) j)) :
    C.turn i*x ∈ D.atlas := by
  rcases D.cross i m (Or.inl (D.ascent i j k)) with h|h
  · exact ⟨i,j+1,k,h⟩
  exact ⟨!i,j,k.le,h⟩

theorem closed (i : Bool) {x : G} (m : x ∈ D.atlas) : C.turn i*x ∈ D.atlas := by
  obtain ⟨b,j,k,h⟩ := m
  rcases k.eq_or_lt with rfl|t
  · rw [D.cap,←D.cap i] at h
    exact D.fold i (j := 5) (by decide) h
  by_cases e : b = !i
  · subst b
    exact D.extend i t h
  have p : b = i := by cases b <;> cases i <;> simp_all
  subst b
  cases j with
  | zero => exact D.extend i (j := 0) (by decide) h
  | succ j => exact D.fold i (j := j) (by omega) h

theorem stable {S : Set G} {a : G} (h : ∀ x ∈ S, a*x ∈ S) : a ∈ stabilizer G S := by
  apply mem_stabilizer_iff.mpr
  apply Set.Finite.eq_of_subset_of_card_le (Set.toFinite _)
  · intro x m
    obtain ⟨y,k,rfl⟩ := Set.mem_smul_set.mp m
    exact h _ k
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_smul_set]

omit [Finite G] in
theorem span {H : Subgroup G} (b : D.B ≤ H) (s : ∀ i, C.turn i ∈ H) : H = ⊤ := by
  have r (i : Bool) : C.pos i ≤ H := (D.roots _).trans (D.u_le.trans b)
  have n (i : Bool) : C.neg i ≤ H := by
    rw [←C.swap]
    rintro _ ⟨x,m,rfl⟩
    exact H.mul_mem (H.mul_mem (s i) (r _ m)) (H.inv_mem (s i))
  exact C.span H (fun x => r true (C.left.X_mem x)) (fun x => n true (C.left.Y_mem x))
    (fun x => r false (C.right.X_mem x)) (fun x => n false (C.right.Y_mem x))

theorem cover (x : G) : x ∈ D.atlas := by
  have b : D.B ≤ stabilizer G D.atlas := by
    intro a t
    apply stable
    rintro _ ⟨i,j,k,m⟩
    exact ⟨i,j,k,D.on_left t m⟩
  have u := D.span b (fun i => stable (fun _ m => D.closed i m))
  have v : x ∈ stabilizer G D.atlas := by rw [u]; exact mem_top _
  have e : (1 : G) ∈ D.atlas := ⟨true,0,by decide,D.contains 1⟩
  have z : x*1 ∈ x • D.atlas := Set.mem_smul_set.mpr ⟨1,e,rfl⟩
  rwa [mul_one,mem_stabilizer_iff.mp v] at z

end Gallery

end QIso.Supplement.Hexagon
