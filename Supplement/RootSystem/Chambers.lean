import Supplement.RootSystem.Positions
import Supplement.RootSystem.Opposite
import Supplement.RootSystem.Sylow
import Supplement.OrbitCost.Sizes

/-!
# Chambers and their two counts

Construct the required Sylow subgroup, its normalizer and all
relative positions from the root chart and a word reversing
the positive simple groups. The field orders enter only in
the two product estimates.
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
variable (D : Chart P R) [Fintype R] [Finite G] [IsSimpleGroup G]
  [∀ i, Finite (K i)] (i : I) (p : ℕ) [∀ i, CharP (K i) p] [Fact p.Prime]
  {l : List I} {f : Equiv.Perm I} (r : Reverses P l f)

def chambers (D : Chart P R) (i : I) (p : ℕ) [∀ i, CharP (K i) p] [Fact p.Prime]
    (r : Reverses P l f) : Panels.Chambers P p where
  plus := D.sylow i p
  long := word P l
  flip := f
  disjoint := D.disjoint p r i
  exchange := D.exchange p r
  positive := D.positive
  opposite := r
  diagonal := fun j a => D.torus_normalizes (D.scale j a)
  fold := by
    intro j b h
    obtain ⟨t,c,k,e⟩ := D.fold j b ((D.normalizer p).le h)
    exact ⟨t,c,D.normalizes k,e⟩
  positions := D.positions
  cover := by
    intro g
    obtain ⟨u,m,h⟩ := D.representative g
    exact ⟨u,le_normalizer m,h⟩
  reverse := by
    rintro _ ⟨t,rfl⟩
    exact ⟨l++t,by dsimp only; rw [append,move_mul]⟩
  descent := by
    rintro _ ⟨t,rfl⟩ h
    exact D.detect h

theorem strong : (D.chambers i p r).Strong := D.representative

theorem sizes [Fintype I] {q N d : ℕ} (a : Nat.card I ≤ 4)
    (b : (∏ x, Nat.card (D.A x)) ≤ q ^ N)
    (c : (∏ j, Nat.card (K j)) ≤ q ^ d) : (D.chambers i p r).Sizes q N d :=
  ⟨a,D.strong i p r,(D.order p).trans b,D.cost.trans b,c⟩

include D i p r
theorem outer (a : Nat.card I ≤ 4) : IsSolvable (Factors.Out G) :=
  (D.chambers i p r).four_outer a

theorem automorphisms [Fintype I] {q N d : ℕ} (a : Nat.card I ≤ 4)
    (b : (∏ x, Nat.card (D.A x)) ≤ q ^ N)
    (c : (∏ j, Nat.card (K j)) ≤ q ^ d) :
    Nat.card (MulAut G) ≤ q ^ (3*N + 2*d) :=
  (D.sizes i p r a b c).count

end Chart

end QIso.Supplement.RootSystem
