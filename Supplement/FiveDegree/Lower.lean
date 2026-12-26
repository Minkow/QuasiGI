import Supplement.FiveDegree.Mass
import Supplement.FiveDegree.Restriction
import Supplement.FiveDegree.Odd

/-!
# From additive labels to permutation degree

With trivial field involution the general bound is q(q+1)/2.
Over a prime field, additive closure supplies all scalar multiples
and improves it to q(q-1). For a twisted model retain the width
in the count of a full level.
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

theorem transfer {q s d : ℕ} (a : 2 ≤ q) (m : q^2+1 ≤ 2*s)
    (b : q*(s-1) ≤ (q-1)*d) : q*(q+1) ≤ 2*d := by
  have k : q^2 ≤ 2*(s-1)+1 := by have := Nat.pow_le_pow_left a 2; omega
  have t := Nat.mul_le_mul_left q k
  have j : q-1+1 = q := by omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q-1)
  nlinarith [congrArg (fun z => z * (q*(q+1))) j]

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite K] [Finite V] {X : Type w} [MulAction (Recognition.Derived O) X] [Finite X]
open MulAction

theorem ordinary (hi : finrank K V = 5) (f : ∀ a, O.s.σ a = a) (h : width O = 1)
    {Z : Type u} [CommGroup Z] [Finite Z] (c : PrimeLine Z) {g : K → Z}
    (l : AdditiveLabel g) (b : ∃ a, g a ≠ 1)
    {z : R} (m : z ∈ labels P l X) (n : z ≠ 0) :
    Nat.card K * (Nat.card K + 1) ≤ 2 * Nat.card X := by
  letI := Implementer.finiteLinear K V
  have e : finrank K R = 3 := by have := P.rank; omega
  obtain ⟨Q⟩ := PolarIndex.pair P.residual (by omega)
  obtain ⟨o,r⟩ := PolarIndex.odd_line Q.residual (by have := Q.rank; omega) f
  have t := stability P l X (by omega)
  have v := count_labels P l X (by omega) b
  let x := m.choose
  have a : (0 : R) ∈ labels P l X := ⟨x,AddSubgroup.zero_mem _⟩
  have q : 2 ≤ Nat.card K := Finite.one_lt_card
  by_cases short : ∀ y : X, (stabilizer (group P) y).index ≤ Nat.card K
  · exact transfer q ((single_mass e f r t a m n).trans (Nat.mul_le_mul_left _ v))
      (short_orbits c short)
  push_neg at short
  obtain ⟨y,j⟩ := short
  have p := j.trans_le (restrictions P l c (stabilizer (group P) y))
  rw [h,mul_one] at p
  have u := double_mass e f r t o h p (fun _ u => ⟨y,u⟩)
  have w := v.trans (support_bound _ _ c)
  nlinarith

theorem prime_rows (hi : finrank K V = 5) (p : (Nat.card K).Prime)
    {Z : Type u} [CommGroup Z] [Finite Z] (c : PrimeLine Z) {g : K → Z}
    (l : AdditiveLabel g) (b : ∃ a, g a ≠ 1)
    {z : R} (m : z ∈ labels P l X) (n : z ≠ 0) :
    (Nat.card K - 1)*Nat.card K ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  have e : finrank K R = 3 := by have := P.rank; omega
  obtain ⟨Q,u⟩ := align P.residual (by omega) n
  have t := stability P l X (by omega)
  have v := (count_labels P l X (by omega) b).trans (support_bound _ _ c)
  obtain ⟨x,h⟩ := m
  have a (w : Kˣ) : w.val ≠ 0 ∧ ∃ y ∈ labels P l X, P.residual.B y Q.u = w.val := by
    refine ⟨w.ne_zero,w.val • z,⟨x,?_⟩,?_⟩
    · obtain ⟨k,j⟩ := prime_cast p w.val
      rw [←j,Nat.cast_smul_eq_nsmul]
      exact AddSubgroup.nsmul_mem _ h k
    rw [P.residual.B.scale_left,u,mul_one,P.residual.twist,prime_fixed p]
  let j (w : Kˣ) : Active P.residual (labels P l X) Q.u := ⟨w.val,a w⟩
  have i := Nat.card_le_card_of_injective j
    (fun _ _ h => Units.ext (congrArg (fun v : Active P.residual (labels P l X) Q.u => v.val) h))
  rw [Nat.card_units] at i
  have d := row_total Q t
  rw [e,show 3-2 = 1 by decide,pow_one] at d
  apply le_trans _ v
  exact (Nat.mul_le_mul i (Nat.le_mul_of_pos_right _ (width_pos _))).trans
    ((Nat.le_add_right _ _).trans d)

theorem twisted (hi : finrank K V = 5) (p : Twisted O.s)
    {Z : Type u} [CommGroup Z] [Finite Z] (c : PrimeLine Z) {g : K → Z}
    (l : AdditiveLabel g) (b : ∃ a, g a ≠ 1)
    {z : R} (m : z ∈ labels P l X) (n : z ≠ 0) :
    (Nat.card K - 1)*(Nat.card K * width O) + Nat.card K ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  have e : finrank K R = 3 := by have := P.rank; omega
  have a : (0 : R) ∈ labels P l X := ⟨m.choose,AddSubgroup.zero_mem _⟩
  have r : Wide P.residual := Or.inr ⟨e.ge,p⟩
  have v := (count_labels P l X (by omega) b).trans (support_bound _ _ c)
  have t := (stability P l X (by omega)).level a r m n
  have u := (level_floor (O := P.residual) r z).trans (t.trans v)
  rw [e,show 3-2 = 1 by decide,pow_one] at u
  exact u

end QIso.Supplement.FiveDegree
