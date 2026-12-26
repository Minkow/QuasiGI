import Supplement.FiveDegree.Pivots
import Supplement.SmallRank.Difference
import Supplement.SmallDegree.Prime

/-!
# Counting nonempty rows

Every represented nonzero pairing supplies a full level slice.
Keep the row at zero separately. It may contain labels from
several such slices for the opposite direction.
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

abbrev Row (O : Model K V) (S : Set V) (u : V) (a : K) :=
  {x : S // O.B x.val u = a}

abbrev Active (O : Model K V) (S : Set V) (u : V) :=
  {a : K // a ≠ 0 ∧ ∃ x ∈ S, O.B x u = a}

variable [Finite K] [Finite V] {S : Set V}

theorem row_count (P : Pair O) (s : Stable O S) (a : Active O S P.u) :
    Nat.card K ^ (finrank K V - 2) * width O ≤ Nat.card (Row O S P.u a.val) := by
  obtain ⟨n,x,m,e⟩ := a.property
  have h : O.B.σ.symm a.val ≠ 0 := (map_ne_zero _).mpr n
  rw [←slice_nz P x h]
  let T := {y // coordinate P x y = O.B.σ.symm a.val}
  have t (y : T) : O.B y.val.val P.u = a.val := O.B.σ.symm.injective y.property
  let j (y : T) : Row O S P.u a.val :=
    ⟨⟨_,s.move (singular_u P) m (e.trans_ne n) ((t y).trans e.symm) y.val.property⟩,t y⟩
  exact Nat.card_le_card_of_injective j
    (fun _ _ b => Subtype.ext (Subtype.ext (congrArg (fun z : Row O S P.u a.val => z.val.val) b)))

theorem row_total (P : Pair O) (s : Stable O S) :
    Nat.card (Active O S P.u) * (Nat.card K ^ (finrank K V - 2) * width O) +
      Nat.card (Row O S P.u 0) ≤ Nat.card S := by
  let A := Active O S P.u
  let T (a : A) := Row O S P.u a.val
  letI := Fintype.ofFinite A
  let j : (Σ a : A, T a) ⊕ Row O S P.u 0 → S := Sum.elim
    (fun y => y.2.val) (fun z => z.val)
  have i : Function.Injective j := by
    rintro (⟨a,y⟩|y) (⟨b,z⟩|z) h
    · have e : a = b := Subtype.ext (y.property.symm.trans
        ((congrArg (fun x : S => O.B x.val P.u) h).trans z.property))
      subst b
      have : y = z := Subtype.ext h
      rw [this]
    · exact False.elim (a.property.1 (y.property.symm.trans
        ((congrArg (fun x : S => O.B x.val P.u) h).trans z.property)))
    · exact False.elim (b.property.1 (z.property.symm.trans
        ((congrArg (fun x : S => O.B x.val P.u) h.symm).trans y.property)))
    exact congrArg Sum.inr (Subtype.ext h)
  have t := Nat.card_le_card_of_injective j i
  rw [Nat.card_sum,Nat.card_sigma] at t
  have k := Finset.sum_le_sum (s := Finset.univ) (fun a _ => row_count P s a)
  rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul] at k
  exact (Nat.add_le_add_right k _).trans t

end QIso.Supplement.FiveDegree
