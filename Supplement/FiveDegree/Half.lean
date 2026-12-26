import Supplement.FiveDegree.Cross

/-!
# A lower bound for each represented level

Take a represented nonzero row. Its columns give at least
(q-1)/2 active columns when q is odd. Equality forces every
active row to meet the zero column, supplying the missing term.
The argument makes no assumption of transitivity on a cone.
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

variable [Finite K] [Finite V] {S : Set V}

theorem half (d : finrank K V = 3) (f : ∀ c, O.s.σ c = c) (q : Odd (Nat.card K))
    (s : Stable O S) {x : V} (m : x ∈ S) (n : x ≠ 0) :
    Nat.card K ^ 2 ≤ 2 * Nat.card S + 1 := by
  obtain ⟨P,t⟩ := align O (by omega) n
  let A := Active O S P.u
  let B := Active O S P.v
  have step := crossed P P P.v (fun a b => read_eq P a b) d f s
  have back := crossed P (SmallRank.reverse P) P.u (fun a b => read_eq P b a) d f s
  let a : A := ⟨1,one_ne_zero,x,m,t⟩
  have b : Nat.card K ≤ (Nat.card B + 1)*2 := (step a).1
  have h := row_total (SmallRank.reverse P) s
  rw [d,show 3-2 = 1 by decide,pow_one] at h
  have c : Nat.card B * Nat.card K + Nat.card (Row O S P.v 0) ≤ Nat.card S :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (width_pos O))) _).trans h
  obtain ⟨r,e⟩ := q
  have j : 2 ≤ Nat.card K := Finite.one_lt_card
  by_cases l : Nat.card K ≤ Nat.card B * 2
  · nlinarith [Nat.mul_le_mul_right (Nat.card K) l]
  letI := Fintype.ofFinite B
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by rw [←Nat.card_eq_fintype_card]; omega)
  obtain ⟨u⟩ := (inferInstance : Nonempty B)
  have t : Nat.card K ≤ (Nat.card A+1)*2 := (back u).1
  choose y my ay by' using fun z : A => (step z).2 (lt_of_not_ge l)
  let g (z : A) : Row O S P.v 0 := ⟨⟨y z,my z⟩,by' z⟩
  have i : Function.Injective g := by
    intro z w k
    exact Subtype.ext ((ay z).symm.trans
      ((congrArg (fun u : Row O S P.v 0 => O.B u.val.val P.u) k).trans (ay w)))
  have v := Nat.card_le_card_of_injective g i
  have g1 : r ≤ Nat.card B := by omega
  have g2 : r ≤ Nat.card A := by omega
  nlinarith [Nat.mul_le_mul_right (Nat.card K) g1]

end QIso.Supplement.FiveDegree
