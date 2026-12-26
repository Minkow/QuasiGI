import Supplement.FiveDegree.Fibre

/-!
# Counting the opposite coordinates

A nonempty row at a nonzero pairing has at least q elements.
If fewer than q/2 nonzero opposite coordinates occur, every
such row has to meet the zero column.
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

theorem crossed (P Q : Pair O) (v : V)
    (cover : ∀ {x y}, O.B x Q.u = O.B y Q.u → O.B x v = O.B y v →
      P.read x = P.read y)
    (d : finrank K V = 3) (f : ∀ c, O.s.σ c = c) (s : Stable O S)
    (a : Active O S Q.u) :
    Nat.card K ≤ (Nat.card (Active O S v) + 1) * 2 ∧
      (Nat.card (Active O S v) * 2 < Nat.card K →
        ∃ z ∈ S, O.B z Q.u = a.val ∧ O.B z v = 0) := by
  obtain ⟨n,x,m,e⟩ := a.property
  let Y := {y // coordinate Q x y = O.B.σ.symm a.val}
  have first (y : Y) : O.B y.val.val Q.u = a.val := O.B.σ.symm.injective y.property
  have mem (y : Y) : y.val.val ∈ S :=
    s.move (singular_u Q) m (e.trans_ne n) ((first y).trans e.symm) y.val.property
  have lower : Nat.card K ≤ Nat.card Y := by
    dsimp only [Y]
    rw [slice_nz Q x ((map_ne_zero _).mpr n),d,show 3-2 = 1 by decide,pow_one]
    exact Nat.le_mul_of_pos_right _ (width_pos O)
  let b (y : Y) := O.B y.val.val v
  have label (y : Y) (p : b y ≠ 0) : b y ≠ 0 ∧ ∃ z ∈ S, O.B z v = b y :=
    ⟨p,_,mem y,rfl⟩
  have cost {T : Type v} [Finite T] (j : Y → T) (u : ∀ y z, j y = j z → b y = b z) :
      Nat.card K ≤ Nat.card T * 2 :=
    lower.trans (pair_bound P d f (fun y : Y => y.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) j
      (fun y z h => cover ((first y).trans (first z).symm) (u y z h))
      (fun y z => y.val.property.1.trans z.val.property.1.symm))
  constructor
  · let j (y : Y) : Option (Active O S v) :=
      if t : b y = 0 then none else some ⟨b y,label y t⟩
    have h (y : Y) : (j y).elim 0 Subtype.val = b y := by
      unfold j
      split
      · exact Eq.symm (by assumption)
      rfl
    have r := cost j (fun y z k => (h y).symm.trans (k.symm ▸ h z))
    letI := Fintype.ofFinite K
    simpa only [Nat.card_eq_fintype_card,Fintype.card_option] using r
  intro k
  by_contra! h
  have p (y : Y) : b y ≠ 0 := h _ (mem y) (first y)
  exact k.not_ge (cost (fun y => (⟨b y,label y (p y)⟩ : Active O S v))
    (fun _ _ e => congrArg Subtype.val e))

end QIso.Supplement.FiveDegree
