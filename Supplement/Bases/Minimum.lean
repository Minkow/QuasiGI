import Supplement.Bases.Tuple
import Supplement.Threshold.Input

/-!
# The minimal coset action of the inner group

We do not extend a minimal action to every automorphism.
Apply the same base estimate with the acting group chosen to
be the inner group itself.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Bases
open Subgroup Primitive Factors Diagonal Overlap
universe u v
variable {G : Type u} [Group G] {T : Type v} [Group T] {n d : ℕ}

theorem minimal [Finite G] [Nontrivial G] :
    ∃ B : Subgroup G, IsCoatom B ∧ B.index = leastIndex G := by
  obtain ⟨U,m,r⟩ := attained G
  obtain ⟨B,h,k⟩ := Primitive.maximal U m
  refine ⟨B,k,le_antisymm ?_ (leastIndex_le k.1)⟩
  rw [←r]
  exact Nat.le_of_dvd (by rw [r]; exact leastIndex_pos G) (Subgroup.index_dvd_of_le h)

variable [Finite T] [IsSimpleGroup T]

theorem inner_action (na : Nonabelian T) :
    ∃ (J : Subgroup (MulAut T)) (h : ContainsInner J) (B : Subgroup J),
      IsCoatom B ∧ ¬ (inside h).range ≤ B ∧
      Nat.card J = Nat.card T ∧ B.index = leastIndex T := by
  let J := (MulAut.conj : T →* MulAut T).range
  have h : ContainsInner J := fun a => ⟨a,rfl⟩
  have o : Function.Surjective (inside h) := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e : T ≃* J := MulEquiv.ofBijective _ ⟨inside_injective h na,o⟩
  haveI : Nontrivial J := e.injective.nontrivial
  obtain ⟨B,m,b⟩ := minimal (G := J)
  exact ⟨J,h,B,m,fun t => m.1 (top_unique ((MonoidHom.range_eq_top.mpr o) ▸ t)),
    Nat.card_congr e.symm.toEquiv,b.trans (leastIndex_iso e).symm⟩

/-- The base assumption on the relevant coset actions of one socle. -/
def OnCosets (T : Type v) [Group T] : Prop :=
  ∀ (J : Subgroup (MulAut T)) (h : ContainsInner J) (B : Subgroup J),
    IsCoatom B → ¬ (inside h).range ≤ B → 2^26 < Nat.card J →
      Bases.HasBase J (J ⧸ B) (Bases.length (Nat.card (J ⧸ B)))

theorem OnCosets.minimum (a : OnCosets T) (na : Nonabelian T) (b : 2^26 < Nat.card T) :
    Nat.card T ≤ leastIndex T ^ 7 := by
  obtain ⟨J,h,B,m,k,n,d⟩ := Bases.inner_action na
  have y := (a J h B m k (by rwa [n])).order
  rw [←B.index_eq_card] at y
  have v : 0 < B.index := lt_of_lt_of_le (by decide) (coset_degree h na k)
  rw [←n,←d]
  exact y.trans (Nat.pow_le_pow_right v (Bases.length_le _))

theorem square (y : 2^26 < Nat.card T → Nat.card T ≤ leastIndex T ^ 7) :
    Threshold.Square T := by
  refine ⟨1,?_⟩
  unfold Threshold.height
  by_cases t : 2^26 < Nat.card T
  · have w := y t
    have m : leastIndex T ≤ max (2^40) (max (leastIndex T) (orderOf (1 : T))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact w.trans ((Nat.pow_le_pow_right (leastIndex_pos T) (by decide : 7 ≤ 20)).trans
      (Nat.pow_le_pow_left m _))
  apply (le_of_not_gt t).trans
  apply le_trans _ (Nat.pow_le_pow_left (le_max_left _ _) 20)
  have a (b c : ℕ) (e : 26 ≤ b*c) : 2^26 ≤ ((2:ℕ)^b)^c := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) e
  exact a 40 20 (by decide)

end QIso.Supplement.Bases
