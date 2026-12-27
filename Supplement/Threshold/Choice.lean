import Supplement.Threshold.Input
import Supplement.RootCone.Conclusion
import Supplement.OctagonOuter.Test
import Supplement.Suzuki.Cost
import Supplement.Ree.Cost
import Supplement.Normalizer.Index

/-!
# One comparison for both the index and the constituent

The order tests rule out all remaining quotients under the new
hypothesis. The same comparison is then used for the transported
normalizer and for the additive embedding.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Diagonal Factors
namespace Threshold
theorem known_pair {T : Type v} [Group T]
    (h : (∃ n, Alternating T n) ∨ SLImage T ∨ LargeClassical T) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  rcases h with ⟨n,k,⟨e⟩⟩|c|c
  · exact pair_transport e.symm (AltAction.pair (I := Fin n) (by rwa [Fintype.card_fin]))
  · exact c.pair
  exact c.pair

variable {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D]
  [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
variable (p : ℕ) [Fact p.Prime] [CharP D p]

omit [Finite D] in
theorem large_of_aut
    (b : Nat.card (MulAut (G ⧸ center G)) ≤ Nat.card (G ⧸ center G)^2)
    (strict : Nat.card V ^ 40 < Nat.card (MulAut (G ⧸ center G)) * Nat.card Dˣ) :
    Nat.card V ^ 19 < Nat.card G := by
  by_contra! h
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  have u := Nat.card_le_card_of_injective _ (smul_left_injective D n)
  rw [Nat.card_units] at strict
  have c := b.trans (Nat.pow_le_pow_left
    ((Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (center G))).trans h) 2)
  have l := Nat.mul_le_mul c ((Nat.sub_le (Nat.card D) 1).trans u)
  rw [←pow_mul,←pow_succ] at l
  exact strict.not_ge (l.trans (Nat.pow_le_pow_right Nat.card_pos (by decide : 19*2+1 ≤ 40)))

theorem choice (input : AutOrderInput.{v} p) (q : Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (dim : 40 ≤ finrank D V)
    (strict : Nat.card V ^ 40 < Nat.card (MulAut (G ⧸ center G)) * Nat.card Dˣ) :
    PermutationConstituent D ρ ∨ ExtendedNatural p D ρ lin := by
  letI := q.simple
  have fail : ¬ Test (G ⧸ center G) :=
    fun t => strict.not_ge (Test.bound faith lin d dim t)
  have known : (∃ n, Alternating (G ⧸ center G) n) ∨ SLImage (G ⧸ center G) ∨
      LargeClassical (G ⧸ center G) := by
    by_cases a : ∃ n, Alternating (G ⧸ center G) n
    · exact Or.inl a
    right
    have c : ClassicalFrom 0 (G ⧸ center G) := by
      by_contra r
      have no : ¬ ExplicitModel (G ⧸ center G) := by
        rintro (c|s|t|z|b|j|o|w)
        · exact r c
        · exact fail s.test
        · exact fail t.test
        · exact fail z.covered.test
        · exact fail b.test
        · exact fail j.test
        · exact fail o.test
        exact fail (w.test (PrimeBridge.nonabelian q))
      exact strict.not_ge (input G D V ρ q faith lin d dim (fun n h => a ⟨n,h⟩) no fail)
    exact (c.split (PrimeBridge.nonabelian q)).imp_right (fun h => h.resolve_right fail)
  have b := Index.aut_pair (known_pair known)
  have order := large_of_aut b strict
  apply alternatives_of q faith lin d (by omega) order
  intro alt sl cl
  have small : ¬ OrderTest (G ⧸ center G) :=
    fun l => order.not_ge (l.bound faith lin d (by omega))
  have allSL : ¬ SLImage (G ⧸ center G) := fun l => l.split.elim sl small
  rcases known with ⟨n,h⟩|h|h
  · exact (alt n h).elim
  · exact (allSL h).elim
  exact (cl h).elim

end Threshold
end QIso.Supplement
