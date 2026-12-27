import Quasigroup.NormalGateTour
import Quasigroup.NormalGateVisits
import Quasigroup.BaseOrder

/-!
# The soluble-intersection test in a quotient

Work in a permutation cover P of G. Only the last membership
test sees the generators D of the denominator. The list T need
only generate the prescribed normal subgroup after projection.
No solubility assumption on the denominator is needed.
-/
set_option autoImplicit false
namespace QIso.Supplement.QuotientGate
open Short Separation Subgroup NormalGate
universe u v
variable {P : Type u} [Group P] {G : Type v} [Group G]

theorem derived_image (f : P →* G) (H : Subgroup P) (i : ℕ) :
    (derived H i).map f = derived (H.map f) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [derived,derived,map_commutator,ih]

/-- An ambient order bound suffices even when the image is
represented only by its kernel. -/
theorem soluble_image [Finite P] {b : ℕ} (room : Nat.card P < 2^(b+1))
    (f : P →* G) (H : Subgroup P) :
    IsSolvable (H.map f) ↔ derived H b ≤ f.ker := by
  constructor
  · intro sol
    obtain ⟨j,z⟩ := (end_iff _).mp sol
    rw [←derived_image,Subgroup.map_eq_bot_iff] at z
    have final := stable H ((Nat.card_le_card_of_injective _ H.subtype_injective).trans_lt room)
    exact (final.contained (lower _ b) j).trans z
  intro h
  exact (end_iff _).mpr ⟨b,by rw [←derived_image,Subgroup.map_eq_bot_iff]; exact h⟩

variable {f : P →* G} (onto : Function.Surjective f)

include onto in
theorem project (T : List P) (g : P) :
    (obstruction T g).map f = obstruction (T.map f) (f g) := by
  rw [obstruction,obstruction,map_normalClosure _ f onto]
  congr 1
  ext y
  simp only [Set.mem_image,Set.mem_setOf_eq,defects,List.mem_map]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(map_commutatorElement f g x).symm⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,map_commutatorElement f g x⟩

def probe (member : P → List P → Bool) (S D T : List P) (b : ℕ) (g : P) :=
  (residual member S (defects T g) b).all fun x => member x D

variable {S D T : List P} {b : ℕ} {N J : Subgroup G}
    {member : P → List P → Bool} (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)
    [Finite P] (room : Nat.card P < 2^(b+1)) (gen : groupOf S = ⊤)
    (den : groupOf D = f.ker) (span : groupOf (T.map f) = N) (R : Restriction N J)

include yes room gen den in
theorem last (U : List P) :
    ((residual member S U b).all fun x => member x D) = true ↔
      IsSolvable ((normalClosure {x | x ∈ U}).map f) := by
  rw [List.all_eq_true,soluble_image room,← result yes room gen]
  simp only [yes,den]
  rw [groupOf,closure_le]
  exact ⟨fun h _ hx => h _ hx,fun h _ hx => h hx⟩

include onto yes room gen den span R in
theorem recognizes (g : P) :
    probe member S D T b g = true ↔ g ∈ J.comap f := by
  rw [probe,last yes room gen den,mem_comap,R.test _ span,← project onto]
  rfl

include onto yes gen den span R in
theorem at_base {X : Type*} [MulAction P X] [Finite X] {V : List X} {d : ℕ}
    (base : Sims.Base (⊤ : Subgroup P) V) (card : Nat.card X ≤ d) (g : P) :
    probe member S D T (Sims.fuel d V.length) g = true ↔ f g ∈ J :=
  recognizes onto yes (base.room card) gen den span R g

end QIso.Supplement.QuotientGate
