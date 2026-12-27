import Supplement.Paired.Columns
import Supplement.Fusion.Power

/-!
# Lower bounds from a table of commutators

With at least 2s independent coordinates, the degree is at least
q to the power s+1. The same calculation applies to a group image
when one nonzero parameter survives.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Subgroup Multiplicative
universe v u
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Directions
variable (P : Directions I F G)

variable {T : Type v} [Group T] {s : ℕ}

def Fused : Prop :=
  ∀ a : F, a ≠ 0 → ∃ g : G, g * P.z 1 = P.z a * g

theorem nontrivial : P.z 1 ≠ 1 :=
  fun e => one_ne_zero (P.faithful (e.trans P.zero.symm))

variable [Finite G] [Finite F] [Finite I]

theorem image (h : P.Independent) (n : 2*s ≤ Nat.card I)
    (ρ : G →* T) (b : ρ (P.z 1) ≠ 1)
    (c : ∀ a : F, a ≠ 0 → ∃ g : T, g * ρ (P.z 1) = ρ (P.z a) * g) :
    Line T (Nat.card F^(s+1)) := by
  let u : P.axis := ⟨P.embed (ofAdd 1),ofAdd 1,rfl⟩
  refine ⟨P.group,inferInstance,inferInstance,ρ.comp P.group.subtype,P.axis,P.record.ker,
    u,Nat.card F^s,P.pairing,?_,?_,b,?_⟩
  · have k : (Nat.card F ^ s)^2 ≤ P.record.ker.index := by
      rw [←pow_mul,P.index h,mul_comm s]
      exact Nat.pow_le_pow_right Nat.card_pos n
    exact (Nat.mul_le_mul_left _ k).trans_eq (card_mul_index _)
  · rw [P.axis_card,pow_succ']
  rintro ⟨_,a,rfl⟩ m
  apply c a.toAdd
  intro l
  apply m
  exact Subtype.ext ((congrArg P.embed (show a = 1 from toAdd.injective l)).trans
    (map_one P.embed))

theorem bound (h : P.Independent) (n : 2*s ≤ Nat.card I) (c : P.Fused) :
    Line G (Nat.card F^(s+1)) :=
  P.image h n (MonoidHom.id G) P.nontrivial c

theorem square (h : P.Independent) (n : 2*s ≤ Nat.card I) (c : P.Fused)
    {a e : ℕ} (v : Nat.card G ≤ Nat.card F^a) (k : 5 ≤ e) (b : e < 40)
    (r : 2^e ≤ Nat.card F^(s+1)) (t : a*2 ≤ (s+1)*(e+1)) :
    Power G (Nat.card G^2) := by
  apply power_of_field (P.bound h n c) Nat.card_pos k b r t
  rw [pow_mul]
  exact Nat.pow_le_pow_left v _

/-- A field-independent sufficient condition, including the binary field. -/
theorem price (h : P.Independent) (n : 2*s ≤ Nat.card I) (c : P.Fused)
    {a : ℕ} (v : Nat.card G ≤ Nat.card F^a) (u : 4 ≤ s)
    (t : a*2 ≤ (s+1) * min 40 (s+2))
    (p : ∃ x y : G, closure {x,y} = ⊤) : Power G (Nat.card (MulAut G)) := by
  let e := min 39 (s+1)
  have b : 2^e ≤ Nat.card F^(s+1) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right 39 (s+1))).trans
      (Nat.pow_le_pow_left Finite.one_lt_card _)
  have y : e+1 = min 40 (s+2) := by unfold e; omega
  exact (P.square h n c v (by unfold e; omega) (by unfold e; omega) b (by rwa [y])).pair p

end Directions

end QIso.Supplement.Fusion
