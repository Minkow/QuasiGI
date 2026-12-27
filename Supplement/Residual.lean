import Supplement.AlternatingGroup.Pair
import Supplement.AlternatingGroup.Outer
import Supplement.RankTwo.Outer
import Supplement.MinusSix.Conclusion
import Supplement.BinaryFour.Alternating
import Supplement.LowPolar.Ends
import Supplement.PolarPair.Generators
import Supplement.NormCircle.Conclusion
import Supplement.Unital.Result
import Supplement.Simplicity.Linear
import Supplement.Simplicity.Polar
import Supplement.Suzuki.Image
import Supplement.Ree.Image
import Supplement.RootStrings.Positive
import Supplement.Panels.Covered
import Supplement.Bruhat.Model
import Supplement.MixedPair.Conclusion
import Supplement.TwoLengths.Model
import Supplement.OctagonOuter.Conclusion
import Supplement.WittDegree.Model

/-!
# The remaining two-generation and outer-group assumptions

The frozen arguments take the unrestricted statements. Here we
separate the groups already covered by direct proofs. Group
isomorphisms can change universes, so the alternating groups on
`Fin n` apply to simple groups in any universe.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Subgroup Module
universe u v

def ClassicalFrom (r : ℕ) (G : Type v) [Group G] : Prop :=
  ∃ (K V : Type v) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : Finite V) (J : Subgroup (V ≃ₗ[K] V)),
    Classical K V J ∧ r ≤ finrank K V ∧ Nonempty (G ≃* Projectivization J)

def LargeClassical (G : Type v) [Group G] : Prop := ClassicalFrom 36 G

theorem ClassicalFrom.weaken {G : Type v} [Group G] {r s : ℕ}
    (c : ClassicalFrom r G) (h : s ≤ r) : ClassicalFrom s G := by
  obtain ⟨K,V,_,_,_,_,_,J,k,t,e⟩ := c
  exact ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,J,k,h.trans t,e⟩

theorem ClassicalFrom.simple {G : Type v} [Group G] (c : ClassicalFrom 5 G) : IsSimpleGroup G := by
  obtain ⟨K,V,_,_,_,_,_,J,r,hi,⟨e⟩⟩ := c
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  suffices IsSimpleGroup (Projectivization J) from e.isSimpleGroup
  rcases r.presentation with h|⟨O,h⟩
  · subst J
    exact Simplicity.linear_simple (by omega : 2 ≤ finrank K V) (Or.inl (by omega))
  subst J
  exact Simplicity.polar_simple hi O

/-- All polar presentations that remain after the low-dimensional
linear and alternating identifications, through dimension six. -/
theorem small_generators {K V G : Type v} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [Finite V] [Group G] [IsSimpleGroup G] {O : Polar.Model K V}
    (lo : 3 ≤ finrank K V) (hi : finrank K V ≤ 6)
    (four : finrank K V = 4 → LowPolar.SplitCase O ∧ 2 < Nat.card K)
    (e : G ≃* Projectivization (fullGroup O)) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := by
  by_cases t : finrank K V = 3 ∨ FixedPair.Enough O.s
  · exact NormCircle.small lo hi t e
  push Not at t
  by_cases d : finrank K V = 4
  · exact Mirror.four_small d (four d).1 (four d).2 t.2 e
  by_cases m : finrank K V = 5
  · exact Mirror.five_small m t.2 e
  exact MinusSix.six (by omega) e

/-- Nonalternating models with direct proofs for all four reductions.
Membership only requires a presentation, not a result about its automorphisms. -/
def ExplicitModel (G : Type v) [Group G] : Prop :=
  ClassicalFrom 0 G ∨ Suzuki.Image G ∨ Ree.Image G ∨ Hexagon.RootModel G ∨
    SimplyLaced.Model G ∨ TwoLengths.Presented G ∨ Octagon.Covered G ∨ Witt.Model G

theorem TwoLengths.Presented.explicit {G : Type v} [Group G] (h : TwoLengths.Presented G) :
    ExplicitModel G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem Octagon.Covered.explicit {G : Type v} [Group G] (h : Octagon.Covered G) :
    ExplicitModel G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

theorem Witt.Model.explicit {G : Type v} [Group G] (h : Witt.Model G) :
    ExplicitModel G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

def PairInput : Prop :=
  ∀ (G : Type v) [Group G] [Finite G] [IsSimpleGroup G], Diagonal.Nonabelian G →
    (∀ n, ¬ Factors.Alternating G n) → ¬ ExplicitModel G → ¬ Hexagon.Pinned G →
      ¬ SimplyLaced.Pinned G → ¬ MixedPair.Pinned G → ¬ Octagon.Pinned G →
        ∃ x y : G, Subgroup.closure {x,y} = ⊤

def SchreierInput : Prop :=
  ∀ (G : Type v) [Group G] [Finite G] [IsSimpleGroup G], Diagonal.Nonabelian G →
    (∀ n, ¬ Factors.Alternating G n) → ¬ ExplicitModel G → ¬ Hexagon.Covered G → ¬ Panels.Covered G →
      IsSolvable (Factors.Out G)

theorem pair_transport {G : Type u} [Group G] {H : Type v} [Group H] (e : G ≃* H)
    (t : ∃ x y : G, Subgroup.closure {x,y} = ⊤) : ∃ x y : H, Subgroup.closure {x,y} = ⊤ :=
  pair_image e.toMonoidHom e.surjective t

theorem Classical.derived_pair {K V : Type v} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] {J : Subgroup (V ≃ₗ[K] V)}
    (r : Classical K V J) (hi : 7 ≤ finrank K V) :
    ∃ x y : Derived J, Subgroup.closure {x,y} = ⊤ := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  rcases r.presentation with h|⟨O,h⟩
  · subst J
    unfold Derived
    rw [special_derived (by omega)]
    exact (LinearImage.special (by omega : 5 ≤ finrank K V)).pair
  subst J
  exact PolarPair.derived_pair hi

theorem ClassicalFrom.pair {G : Type v} [Group G] (c : ClassicalFrom 7 G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨K,V,_,_,_,_,_,J,r,hi,⟨e⟩⟩ := c
  apply pair_transport e.symm
  exact pair_image _ (QuotientGroup.mk'_surjective (center (Derived J))) (r.derived_pair hi)

theorem LargeClassical.pair {G : Type v} [Group G] (c : LargeClassical G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ :=
  ClassicalFrom.pair (ClassicalFrom.weaken c (by decide))

theorem ClassicalFrom.solvable {G : Type v} [Group G] (c : ClassicalFrom 5 G) :
    IsSolvable (Factors.Out G) := by
  obtain ⟨K,V,_,_,_,_,_,J,r,hi,⟨e⟩⟩ := c
  exact Outer.transport e.symm (Outer.classical_solvable r hi)

theorem ClassicalFrom.reduced {G : Type v} [Group G] [IsSimpleGroup G]
    (c : ClassicalFrom 0 G) (na : Diagonal.Nonabelian G) :
    SLImage G ∨ ClassicalFrom 5 G ∨ Unital.Image G ∨ Factors.Alternating G 6 ∨ RankTwo.Image G := by
  by_cases l : SLImage G
  · exact Or.inl l
  obtain ⟨K,V,_,_,_,_,_,J,r,_,⟨e⟩⟩ := c
  right
  obtain ⟨O,rfl,h⟩ := LowPolar.outside_linear e r na l
  rcases h with ⟨d,s⟩|⟨d,s⟩|d
  · exact Or.inr (Or.inl ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,O,d,s,⟨e⟩⟩)
  · right
    right
    by_cases b : 2 < Nat.card K
    · exact Or.inr ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,
        inferInstance,O,d,s,b,⟨e⟩⟩
    have m : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    exact Or.inl (BinaryFour.alternating d (by omega) s e)
  exact Or.inl ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,_,r,d,⟨e⟩⟩

theorem ClassicalFrom.generators {G : Type v} [Group G] [IsSimpleGroup G]
    (c : ClassicalFrom 0 G) (na : Diagonal.Nonabelian G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := by
  rcases c.reduced na with l|h|u|⟨_,⟨e⟩⟩|w
  · exact l.pair
  · obtain ⟨K,V,_,_,_,_,_,J,r,d,⟨e⟩⟩ := h
    by_cases t : 7 ≤ finrank K V
    · apply ClassicalFrom.pair
      exact ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,J,r,t,⟨e⟩⟩
    letI : FiniteDimensional K V := Module.Finite.of_finite
    letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
    rcases r.presentation with g|⟨O,g⟩
    · subst J
      exact (LowPolar.linear_image e (Or.inl (by omega))).pair
    subst J
    exact small_generators (by omega) (by omega) (by intro; omega) e
  · obtain ⟨K,V,_,_,_,_,_,O,d,_,⟨e⟩⟩ := u
    exact small_generators d.ge (by omega) (by intro; omega) e
  · exact pair_transport e.symm (AltAction.pair (I := Fin 6) (by rw [Fintype.card_fin]; decide))
  obtain ⟨K,V,_,_,_,_,_,O,d,s,b,⟨e⟩⟩ := w
  exact small_generators (by omega) (by omega) (fun _ => ⟨s,b⟩) e

theorem PairInput.residual (a : PairInput.{v}) (G : Type v) [Group G] [Finite G]
    [IsSimpleGroup G] (na : Diagonal.Nonabelian G) (alt : ∀ n, ¬ Factors.Alternating G n)
    (c : ¬ ExplicitModel G) : ∃ x y : G, Subgroup.closure {x,y} = ⊤ := by
  by_cases h : Hexagon.Pinned G
  · exact h.pair
  by_cases f : SimplyLaced.Pinned G
  · exact f.pair
  by_cases m : MixedPair.Pinned G
  · exact m.pair
  by_cases o : Octagon.Pinned G
  · exact o.pair
  exact a G na alt c h f m o

theorem ExplicitModel.pair {G : Type v} [Group G] [Finite G] [IsSimpleGroup G]
    (k : ExplicitModel G) (na : Diagonal.Nonabelian G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := by
  rcases k with c|s|r|z|b|p|o|w
  · exact c.generators na
  · exact s.pair
  · exact r.pair
  · exact z.covered.pinned.pair
  · exact b.pair
  · exact p.pair
  · exact o.pinned.pair
  exact w.pair na

theorem PairInput.full (a : PairInput.{v}) : Factors.PairGeneration.{v} := by
  intro G _ _ _ na
  by_cases h : ∃ n, Factors.Alternating G n
  · obtain ⟨n,k,⟨e⟩⟩ := h
    exact pair_transport e.symm (AltAction.pair (I := Fin n) (by rwa [Fintype.card_fin]))
  by_cases k : ExplicitModel G
  · exact k.pair na
  exact a.residual G na (fun n w => h ⟨n,w⟩) k

theorem ClassicalFrom.outer {G : Type v} [Group G] [Finite G] [IsSimpleGroup G]
    (c : ClassicalFrom 0 G) (na : Diagonal.Nonabelian G) : IsSolvable (Factors.Out G) := by
  rcases c.reduced na with l|h|u|⟨_,⟨e⟩⟩|w
  · exact l.solvable na
  · exact h.solvable
  · exact u.outer na
  · exact Outer.transport e.symm (AltAction.solvable (I := Fin 6) (by rw [Fintype.card_fin]; decide))
  exact w.outer

theorem ExplicitModel.outer {G : Type v} [Group G] [Finite G] [IsSimpleGroup G]
    (k : ExplicitModel G) (na : Diagonal.Nonabelian G) :
    IsSolvable (Factors.Out G) := by
  rcases k with c|s|r|d|b|p|o|w
  · exact c.outer na
  · exact s.outer
  · exact r.outer
  · exact d.covered.solvable
  · exact b.outer
  · exact p.outer
  · exact o.outer
  exact w.outer na

theorem SchreierInput.full (a : SchreierInput.{v}) : Factors.Schreier.{v} := by
  intro G _ _ _ na
  by_cases h : ∃ n, Factors.Alternating G n
  · obtain ⟨n,k,⟨e⟩⟩ := h
    exact Outer.transport e.symm (AltAction.solvable (I := Fin n) (by rwa [Fintype.card_fin]))
  by_cases k : ExplicitModel G
  · exact k.outer na
  by_cases y : Hexagon.Covered G
  · exact y.solvable
  by_cases z : Panels.Covered G
  · exact z.solvable
  exact a G na (fun n w => h ⟨n,w⟩) k y z

theorem PairInput.of_full (a : Factors.PairGeneration.{v}) : PairInput.{v} :=
  fun G _ _ _ na _ _ _ _ _ _ => a G na

theorem SchreierInput.of_full (a : Factors.Schreier.{v}) : SchreierInput.{v} :=
  fun G _ _ _ na _ _ _ _ => a G na

end QIso.Supplement
