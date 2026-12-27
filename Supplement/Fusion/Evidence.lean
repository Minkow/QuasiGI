import Supplement.Fusion.Line
import Supplement.Amplification.Model

/-!
# Two ways to certify the same permutation degree

A fused central line suffices on its own. When the pairing has a
larger radical, extra labels may be supplied by conjugation on a
commuting elementary abelian group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Equiv Overlap
universe v w
variable {G U : Type v} [Group G] [Group U] {X : Type w} {d : ℕ}

def Evidence (G : Type v) [Group G] (d : ℕ) : Prop :=
  Line G d ∨ Amplification.Model G d

theorem Evidence.transport (h : Evidence G d) (e : G ≃* U) : Evidence U d :=
  h.imp (fun l => l.transport e) (fun a => a.transport e)

theorem Evidence.degree [Finite X] (h : Evidence G d) (ρ : G →* Perm X)
    (i : Function.Injective ρ) : d ≤ Nat.card X :=
  h.elim (fun l => l.degree ρ i) (fun a => a.degree ρ i)

theorem Evidence.minimum [Finite G] [IsSimpleGroup G] (h : Evidence G d) :
    d ≤ leastIndex G := by
  rcases h with l|a
  · exact l.minimum
  obtain ⟨Y,_,ρ,i,s⟩ := Index.least G
  exact (a.degree ρ i).trans_eq s

end QIso.Supplement.Fusion
