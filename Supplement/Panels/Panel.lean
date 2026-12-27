import Supplement.Chamber.Panel

/-!
# One adjacent double coset

The positive group and diagonal matrices lie in B. Each b s can be
rewritten as X(t) s b'. The rank-one calculation makes the union of
the resulting cosets and B stable under the panel generators.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

variable {F : Type v} [Field F]

structure Panel (R : Axis F G) (B : Subgroup G) : Prop where
  pos : R.pos ≤ B
  diagonal : ∀ a : Fˣ, R.scale a ∈ B
  fold : ∀ b ∈ B, ∃ t : F, ∃ c ∈ B, b * R.s = R.X t * R.s * c

def cells (R : Axis F G) (B : Subgroup G) : Set G :=
  (B : Set G) ∪ Set.range fun z : F × B => R.X z.1 * R.s * z.2.val

namespace Panel
variable {R : Axis F G} {B : Subgroup G} (h : Panel R B)
include h

theorem cover {b c : G} (m : b ∈ B) (n : c ∈ B) : b * R.s * c ∈ cells R B := by
  obtain ⟨t,y,w,e⟩ := h.fold b m
  exact Or.inr ⟨(t,⟨y*c,B.mul_mem w n⟩),show R.X t*R.s*(y*c) = b*R.s*c by rw [e,mul_assoc
    (R.X t * R.s)]⟩

theorem left {b : G} (m : b ∈ B) (x : G) (t : x ∈ cells R B) : b*x ∈ cells R B := by
  rcases t with k|⟨⟨a,c⟩,rfl⟩
  · exact Or.inl (B.mul_mem m k)
  rw [←mul_assoc,←mul_assoc]
  exact h.cover (B.mul_mem m (h.pos (R.X_mem a))) c.property

theorem turn (x : G) (t : x ∈ cells R B) : R.s*x ∈ cells R B := by
  rcases t with k|⟨⟨a,c⟩,rfl⟩
  · simpa using h.cover B.one_mem k
  change R.s*(R.X a * R.s * c.val) ∈ _
  by_cases n : a = 0
  · rw [n,R.zero,one_mul,←mul_assoc,R.s_square]
    exact Or.inl (B.mul_mem (h.diagonal _) c.property)
  have l : R.Y a⁻¹ * R.s = R.s * R.X (-a⁻¹) := by
    rw [Axis.s,R.reflect,neg_neg]
  rw [←mul_assoc,←mul_assoc,R.gauss a n,mul_assoc _ (R.Y _),l,←mul_assoc,mul_assoc
    (_ * R.s) (R.X _)]
  exact h.cover (B.mul_mem (h.pos (R.X_mem _)) (h.diagonal _))
    (B.mul_mem (h.pos (R.X_mem _)) c.property)

theorem stabilizes [Finite G] : B ⊔ R.negRoot ≤ MulAction.stabilizer G (cells R B) := by
  let W := MulAction.stabilizer G (cells R B)
  have l : B ≤ W := fun _ t => Gallery.stable (h.left t)
  have s : R.s ∈ W := Gallery.stable h.turn
  apply sup_le l
  rw [←R.swapped]
  rintro _ ⟨x,m,rfl⟩
  exact W.mul_mem (W.mul_mem s (l (h.pos m))) (W.inv_mem s)

variable [Finite F] [Finite G]

theorem size : Nat.card (B ⊔ R.negRoot : Subgroup G) ≤
    (1 + Nat.card F) * Nat.card B := by
  have i : ((B ⊔ R.negRoot : Subgroup G) : Set G) ⊆ cells R B := by
    intro x m
    have v : x * 1 ∈ x • cells R B := Set.mem_smul_set.mpr ⟨1,Or.inl B.one_mem,rfl⟩
    rwa [mul_one,MulAction.mem_stabilizer_iff.mp (h.stabilizes m)] at v
  let f (z : F × B) := R.X z.1 * R.s * z.2.val
  have b : Nat.card (Set.range f) ≤ Nat.card (F × B) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  rw [add_mul,one_mul,←Nat.card_prod]
  exact ((Set.ncard_le_ncard i).trans (Set.ncard_union_le _ _)).trans
    (Nat.add_le_add le_rfl b)

theorem recover {V : Subgroup G} (d : V ⊓ B = ⊥) (k : R.negRoot ≤ V) :
    V ⊓ (B ⊔ R.negRoot) = R.negRoot := by
  have t : 1 < Nat.card R.negRoot := by rw [R.neg_card]; exact Finite.one_lt_card
  apply slice_exact (le_inf k le_sup_right) t
  rw [R.neg_card]
  exact slice_bound d le_sup_left h.size

end Panel

end QIso.Supplement.Panels
