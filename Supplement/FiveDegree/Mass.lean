import Supplement.FiveDegree.Half
import Supplement.FiveDegree.Distinct

/-!
# One or two represented levels

Count each nonzero level without the origin. A point stabilizer
with large index will give an additive subgroup meeting two such
levels, including when one is the singular cone.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index SmallDegree

def piece (O : Model K V) (S : Set V) (x : V) : Set V :=
  {z | z ∈ S ∧ z ≠ 0 ∧ Same O z x}

variable [Finite K] [Finite V] {S : Set V}
  (d : finrank K V = 3) (f : ∀ c, O.s.σ c = c) (q : Odd (Nat.card K)) (s : Stable O S)
include d f q s

theorem mass {x : V} (m : x ∈ S) (n : x ≠ 0) :
    Nat.card K ^ 2 ≤ 2 * Nat.card (piece O S x) + 1 := by
  have k : Stable O (piece O S x) := by
    constructor
    intro v a b h r p t l
    have y : b ≠ 0 := fun e => p (t.symm.trans (by rw [e,O.B.zero_left]))
    exact ⟨s.move h r.1 p t l,y,l.1.trans r.2.2.1,l.2.trans r.2.2.2⟩
  exact half d f q k ⟨m,n,rfl,rfl⟩ n

theorem single_mass (z : (0 : V) ∈ S) {x : V} (m : x ∈ S) (n : x ≠ 0) :
    Nat.card K ^ 2 + 1 ≤ 2 * Nat.card S := by
  let y : S := ⟨0,z⟩
  let j (u : piece O S x) : {t : S // t ≠ y} :=
    ⟨⟨u.val,u.property.1⟩,fun e => u.property.2.1 (congrArg Subtype.val e)⟩
  have b := Nat.card_le_card_of_injective j (fun _ _ e =>
    Subtype.ext (congrArg (fun v : {t : S // t ≠ y} => v.val.val) e))
  rw [except_one] at b
  have := mass d f q s m n
  have r : 2 ≤ Nat.card K ^ 2 :=
    Nat.le_self_pow (by decide : 2 ≠ 0) 2 |>.trans (Nat.pow_le_pow_left Finite.one_lt_card _)
  omega

theorem double_mass (o : (2 : K) ≠ 0) (w : width O = 1)
    {A : AddSubgroup V} (a : Nat.card K < Nat.card A) (b : (A : Set V) ⊆ S) :
    Nat.card K ^ 2 ≤ Nat.card S + 1 := by
  obtain ⟨x,m,n,y,l,j,e⟩ := two_levels d o w a
  let k : piece O S x ⊕ piece O S y → S :=
    Sum.elim (fun z => ⟨z.val,z.property.1⟩) (fun z => ⟨z.val,z.property.1⟩)
  have r (u : piece O S x) (v : piece O S y) (t : u.val = v.val) : False := by
    have h := u.property.2.2
    rw [t] at h
    exact e ⟨h.1.symm.trans v.property.2.2.1,h.2.symm.trans v.property.2.2.2⟩
  have i : Function.Injective k := by
    rintro (u|v) (y|z) t
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun u : S => u.val) t))
    · exact False.elim (r u z (congrArg Subtype.val t))
    · exact False.elim (r y v (congrArg Subtype.val t.symm))
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun u : S => u.val) t))
  have h := Nat.card_le_card_of_injective k i
  rw [Nat.card_sum] at h
  have := mass d f q s (b m) n
  have := mass d f q s (b l) j
  omega

end QIso.Supplement.FiveDegree
