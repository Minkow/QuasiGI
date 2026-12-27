import Supplement.SmallWitt.LongCycle

/-!
# Unique completion in the small Witt systems

A determining set is one point short of a block. The argument
is uniform for the systems on eleven and twelve points.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {X : Type u} {r : ℕ}

structure Little (X : Type u) (r : ℕ) where
  size : Nat.card X = r + 11
  blocks : Set (Set X)
  card : ∀ {B}, B ∈ blocks → B.ncard = r + 5
  through : ∀ {A : Set X}, A.ncard = r + 4 → ∃! B, B ∈ blocks ∧ A ⊆ B

def PreservesLittle (G : Type v) [Group G] [MulAction G X] (S : Little X r) : Prop :=
  ∀ (g : G) {B}, B ∈ S.blocks → g • B ∈ S.blocks

namespace Little
variable (S : Little X r) {A B : Set X} {x y : X} [Finite X]

omit [Finite X] in
theorem new_point (a : A.ncard = r+4) (b : insert x A ∈ S.blocks) : x ∉ A := by
  intro m
  rw [Set.insert_eq_of_mem m] at b
  have h := S.card b
  omega

theorem complete (a : A.ncard = r+4) : ∃! x, insert x A ∈ S.blocks := by
  obtain ⟨B,⟨m,w⟩,h⟩ := S.through a
  obtain ⟨x,e⟩ := Set.ncard_eq_one.mp (show (B \ A).ncard = 1 by
    rw [Set.ncard_diff w,S.card m,a]; omega)
  have t : insert x A = B := by
    rw [←Set.singleton_union,←e,Set.diff_union_of_subset w]
  refine ⟨x,show insert x A ∈ S.blocks by rwa [t],fun y k => ?_⟩
  have u := S.new_point a k
  exact (show y ∈ ({x} : Set X) by
    rw [←e,←h (insert y A) ⟨k,Set.subset_insert _ _⟩]
    exact ⟨Set.mem_insert _ _,u⟩)

theorem last_fixed {G : Type v} [Group G] [MulAction G X] {g : G}
    (d : PreservesLittle G S) (a : A.ncard = r+4) (b : insert x A ∈ S.blocks)
    (f : ∀ z ∈ A, g • z = z) : g • x = x := by
  have q : g • A = A := by
    ext z
    constructor
    · rintro ⟨w,h,rfl⟩
      exact show g • w ∈ A by rwa [f _ h]
    exact fun m => Set.mem_smul_set.mpr ⟨z,m,f z m⟩
  apply (S.complete a).unique _ b
  rw [←q,←Set.smul_set_insert]
  exact d g b

end Little

end

/-!
## Three more fixed points

Fix a block pointwise and one outside point. Adjoin that point
to all but three points of the block. Completion then sends the
three remaining points injectively to new fixed points.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {r : ℕ} {S : Little X r}
namespace PreservesLittle
variable (d : PreservesLittle G S) {A B C U : Set X} {x y z : X} {g : G} [Finite X]
include d

theorem partners (b : B ∈ S.blocks) (m : x ∉ B) (h : g • x = x)
    (f : ∀ z ∈ B, g • z = z) :
    r+9 ≤ (Function.fixedPoints (toPermHom G X g)).ncard := by
  letI : Nonempty X := ⟨x⟩
  let F := Function.fixedPoints (toPermHom G X g)
  obtain ⟨U,u,p⟩ := Set.exists_subset_card_eq (by rw [S.card b]; omega : r+2 ≤ B.ncard)
  let A := insert x U
  have a : A.ncard = r+3 := by
    unfold A
    rw [Set.ncard_insert_of_notMem (fun e => m (u e)),p]
  have q (w : X) (i : w ∉ A) : (insert w A).ncard = r+4 := by
    rw [Set.ncard_insert_of_notMem i,a]
  have v (z : X) (t : z ∈ B \ U) : z ∉ A :=
    not_or.mpr ⟨fun e => m (e ▸ t.1),t.2⟩
  choose! y k using fun z (t : z ∈ B \ U) => (S.complete (q z (v z t))).exists
  have fresh (z : X) (t : z ∈ B \ U) : y z ∉ insert z A :=
    S.new_point (q z (v z t)) (k z t)
  have fixed (z : X) (t : z ∈ B \ U) : y z ∈ F := by
    apply S.last_fixed d (q z (v z t)) (k z t)
    rintro w (rfl|rfl|l)
    · exact f _ t.1
    · exact h
    exact f _ (u l)
  have image (z : X) (t : z ∈ B \ U) : y z ∈ F \ insert x B := by
    refine ⟨fixed z t,?_⟩
    rintro (e|j)
    · exact fresh z t (Or.inr (Or.inl e))
    have l : insert (y z) (insert z U) ⊆ B :=
      Set.insert_subset_iff.mpr ⟨j,Set.insert_subset_iff.mpr ⟨t.1,u⟩⟩
    have w : insert (y z) (insert z U) ⊆ insert (y z) (insert z A) :=
      Set.insert_subset_insert (Set.insert_subset_insert (Set.subset_insert _ _))
    have i := fresh z t
    have len : (insert (y z) (insert z U)).ncard = r+4 := by
      rw [Set.ncard_insert_of_notMem (fun e => i (Set.insert_subset_insert
        (Set.subset_insert x U) e)),Set.ncard_insert_of_notMem t.2,p]
    have E := (S.through len).unique ⟨k z t,w⟩ ⟨b,l⟩
    exact m (E ▸ (show x ∈ insert (y z) (insert z A) by simp [A]))
  have inj : Set.InjOn y (B \ U) := by
    intro z t w i e
    apply (S.complete (q _ (fun j => fresh z t (Or.inr j)))).unique
    · rw [Set.insert_comm]; exact k z t
    rw [e,Set.insert_comm]; exact k w i
  have sub : insert x B ⊆ F := Set.insert_subset_iff.mpr ⟨h,fun z => f z⟩
  have c := Set.ncard_le_ncard_of_injOn y image inj
  rw [Set.ncard_diff u,S.card b,p,Set.ncard_diff sub,
    Set.ncard_insert_of_notMem m,S.card b] at c
  change r+9 ≤ F.ncard
  omega

end PreservesLittle

end

end QIso.Supplement.Witt
