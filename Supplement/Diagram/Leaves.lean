import Supplement.Primitive.Degree
import Mathlib.Data.Set.Finite.Lemmas

/-!
# An automorphism of a forest is determined on the leaves

Include isolated vertices among the leaves. If the automorphism moves
a vertex, take the union of the moved vertices and their neighbors.
Each fixed vertex in the union has two different moved neighbors.
Peeling this union therefore gives a moved leaf.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Diagram
open Equiv Subgroup
universe u v
variable {I : Type u} {G : Type v} [Group G] {D : I → I → Prop}

def Leaf (D : I → I → Prop) (i : I) := ∀ j k, D i j → D i k → j = k

def Peels (D : I → I → Prop) : Prop :=
  ∀ S : Set I, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, D i j → D i k → j = k

abbrev Leaves (D : I → I → Prop) := {i : I // Leaf D i}

theorem by_order [Finite I] (r : I → ℕ)
    (h : ∀ i j k, r i ≤ r j → r i ≤ r k → D i j → D i k → j = k) :
    Peels D := by
  intro S n
  obtain ⟨i,m,b⟩ := Set.exists_min_image S r (Set.toFinite S) n
  exact ⟨i,m,fun j p k q => h i j k (b j p) (b k q)⟩

theorem fixed (s : ∀ i j, D i j → D j i) (p : Peels D) (f : Perm I)
    (a : ∀ i j, D i j → D (f i) (f j)) (l : ∀ i, Leaf D i → f i = i) :
    f = 1 := by
  apply Equiv.ext
  intro i
  change f i = i
  by_contra b
  let S := {v : I | f v ≠ v ∨ ∃ w, f w ≠ w ∧ D v w}
  obtain ⟨v,h,t⟩ := p S ⟨i,Or.inl b⟩
  have k : f v = v := by
    by_contra e
    apply e
    exact l v (fun j m u w =>
      t j (Or.inr ⟨v,e,s _ _ u⟩) m (Or.inr ⟨v,e,s _ _ w⟩) u w)
  obtain ⟨w,u,d⟩ := h.resolve_left (not_not.mpr k)
  have m := a _ _ d
  rw [k] at m
  exact u (t _ (Or.inl (fun e => u (f.injective e))) _ (Or.inl u) m d)

theorem carried (f : Perm I) (v : ∀ i j, D (f i) (f j) ↔ D i j) (i : I) :
    Leaf D i ↔ Leaf D (f i) := by
  constructor
  · intro h j k x y
    obtain ⟨j,rfl⟩ := f.surjective j
    obtain ⟨k,rfl⟩ := f.surjective k
    exact congrArg f (h j k ((v _ _).mp x) ((v _ _).mp y))
  intro h j k x y
  exact f.injective (h _ _ ((v _ _).mpr x) ((v _ _).mpr y))

end QIso.Supplement.Diagram
