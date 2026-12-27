import Supplement.Fusion.Evidence
import Supplement.Threshold.Tests
import Supplement.FiveDegree.Cost
import Supplement.Primitive.Compatibility

/-!
# Using a single lower bound in the two order estimates

A power estimate for an ordinary group order suffices after squaring.
A better automorphism estimate can be used directly, without a
generating pair. Neither argument requires the minimal action of the
simple group to extend to an almost simple group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Subgroup MulAction Index
universe v w
variable {G U : Type v} [Group G] [Group U] {X : Type w}

open Equiv Primitive Factors Threshold

def Power (G : Type v) [Group G] (n : ℕ) : Prop :=
  ∃ d e : ℕ, Evidence G d ∧ 5 ≤ e ∧ e < 40 ∧ 2^e ≤ d ∧ n ≤ d^(e+1)

variable {n t : ℕ}

theorem Power.mono (h : Power G n) (l : t ≤ n) : Power G t := by
  obtain ⟨d,e,b,o,r,s,p⟩ := h
  exact ⟨d,e,b,o,r,s,l.trans p⟩

theorem Power.transport (h : Power G n) (e : G ≃* U) : Power U n := by
  obtain ⟨d,l,b,o,r,s,p⟩ := h
  exact ⟨d,l,b.transport e,o,r,s,p⟩

theorem power_of_evidence {a j q e : ℕ} (l : Evidence G (q^j))
    (p : 0 < q) (k : 5 ≤ e) (b : e < 40) (r : 2^e ≤ q^j)
    (s : a ≤ j*(e+1)) (t : n ≤ q^a) : Power G n := by
  refine ⟨q^j,e,l,k,b,r,?_⟩
  rw [←pow_mul]
  exact t.trans (Nat.pow_le_pow_right p s)

theorem power_of_field {a j q e : ℕ} (l : Line G (q^j))
    (p : 0 < q) (k : 5 ≤ e) (b : e < 40) (r : 2^e ≤ q^j)
    (s : a ≤ j*(e+1)) (t : n ≤ q^a) : Power G n :=
  power_of_evidence (Or.inl l) p k b r s t

theorem power_of_labels {a j q e : ℕ} (l : Amplification.Model G (q^j))
    (p : 0 < q) (k : 5 ≤ e) (b : e < 40) (r : 2^e ≤ q^j)
    (s : a ≤ j*(e+1)) (t : n ≤ q^a) : Power G n :=
  power_of_evidence (Or.inr l) p k b r s t

variable [Finite G]

theorem Power.pair (h : Power G (Nat.card G^2))
    (p : ∃ x y : G, closure {x,y} = ⊤) : Power G (Nat.card (MulAut G)) :=
  h.mono (Index.aut_pair p)

variable [IsSimpleGroup G]

theorem Power.test (h : Power G (Nat.card (MulAut G))) : Test G := by
  obtain ⟨d,e,l,_,k,r,t⟩ := h
  have m : d ≤ height (1 : G) :=
    l.minimum.trans ((le_max_left _ _).trans (le_max_right _ _))
  exact ⟨1,t.trans ((Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) r) k).trans
    (Nat.pow_le_pow_left m _))⟩

theorem Power.component (p : Power G (Nat.card (MulAut G)))
    (na : Diagonal.Nonabelian G) (J : Subgroup (MulAut G)) (h : ContainsInner J)
    [Finite X] (ρ : J →* Perm X) (i : Function.Injective ρ) :
    ComponentCost (Nat.card X) (bits J) := by
  obtain ⟨d,e,l,b,_,r,t⟩ := p
  have u := l.degree (ρ.comp (inside h)) (i.comp (inside_injective h na))
  have v := r.trans u
  have y : 2^5 ≤ Nat.card X := (Nat.pow_le_pow_right (by decide : 0 < 2) b).trans v
  exact ⟨fun _ => FiveDegree.from_power v
    (J.card_le_card_group.trans (t.trans (Nat.pow_le_pow_left u _))) Nat.card_pos,
    fun _ => False.elim (by omega)⟩

end QIso.Supplement.Fusion
