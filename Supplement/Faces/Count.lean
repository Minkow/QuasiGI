import Supplement.Faces.Labels

/-!
# At most three singular point actions up to equivalence

A point label specifies one orbit. For all other labels the
dimension is determined by the ambient dimension. Among any
three such labels two are in the same orbit. In dimension four
split extensions already give one orbit for each dimension.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Faces
open Module Submodule Polar Isometry Recognition
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W L : Submodule K V} {x y z r : V}

variable [Finite V] [Finite K] (hi : PolarRange O)
include hi

theorem count {G : Type u} [Group G] [Finite G] (E : Cover (Recognition.Derived O) G)
    {I : Type w} (C : I → Cover (Recognition.Derived O) G) (p : ℕ) [Fact p.Prime] [CharP K p]
    (uniq : ∀ i j, (∃ e, Matches (polarAction (C i)) (polarAction (C j)) e) → i = j) :
    Nat.card I ≤ if finrank K V = 4 then 2 else 3 := by
  have := hi.dim
  choose U h using fun i => label hi E (C i) p
  have id (i j : I) (a : Related O (U i) (U j)) : i = j :=
    uniq i j (Label.matches hi (h i) (h j) a)
  by_cases four : finrank K V = 4
  · rw [if_pos four]
    let dim (i : I) : Fin 2 := ⟨finrank K (U i) - 1,by have := (h i).size; omega⟩
    have inj : Function.Injective dim := by
      intro i j e
      have d : finrank K (U i) - 1 = finrank K (U j) - 1 := congrArg Fin.val e
      have p := (h i).size
      have q := (h j).size
      exact id i j (same hi (h i).total (h j).total (by omega) (.inr four))
    exact (Nat.card_le_card_of_injective dim inj).trans_eq (Nat.card_fin 2)
  rw [if_neg four]
  let R (i : I) : Prop := finrank K (U i) = 1
  have pts (i j : I) (a : R i) (b : R j) : i = j :=
    id i j (same hi (h i).total (h j).total (b.trans a.symm) (by unfold R at b; omega))
  by_cases k : ∀ i, R i
  · haveI : Subsingleton I := ⟨fun i j => pts i j (k i) (k j)⟩
    exact (Nat.card_le_card_of_injective (fun _ : I => (0 : Fin 3))
      (fun _ _ _ => Subsingleton.elim _ _)).trans_eq (Nat.card_fin 3)
  push Not at k
  obtain ⟨j,n⟩ := k
  have eq (i : I) (m : ¬ R i) : finrank K (U i) = finrank K (U j) := by
    have r := (h i).size.resolve_left m
    have s := (h j).size.resolve_left n
    omega
  let code (i : I) : Fin 3 := if R i then 0 else if i = j then 1 else 2
  have inj : Function.Injective code := by
    intro i k m
    unfold code at m
    by_cases a : R i
    · by_cases b : R k
      · exact pts i k a b
      rw [if_pos a,if_neg b] at m
      split at m <;> contradiction
    by_cases b : R k
    · rw [if_neg a,if_pos b] at m
      split at m <;> contradiction
    rw [if_neg a,if_neg b] at m
    rcases two hi (h j).total (h i).total (h k).total (eq i a) (eq k b) with e|e|e
    · have u := id _ _ e
      rw [if_pos u.symm] at m
      split at m
      · rename_i t
        exact u.symm.trans t.symm
      contradiction
    · have u := id _ _ e
      rw [if_pos u.symm] at m
      split at m
      · rename_i t
        exact t.trans u
      contradiction
    exact id _ _ e
  exact (Nat.card_le_card_of_injective code inj).trans_eq (Nat.card_fin 3)

end QIso.Supplement.Faces
