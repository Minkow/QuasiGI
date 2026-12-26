import Supplement.FiveDegree.Labels
import Supplement.SmallDegree.Recurrence

/-!
# Closing the label set under a single pivot

One pivot suffices to fill a slice with a prescribed nonzero
pairing. If the field involution is nontrivial, these pivots
connect each level even in residual dimension three.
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

structure Stable (O : Model K V) (S : Set V) : Prop where
  move : ∀ {v x y : V}, Singular O v → x ∈ S → O.B x v ≠ 0 → O.B y v = O.B x v →
    Same O y x → y ∈ S

theorem Stable.level [Finite K] [Finite V] {S : Set V} (s : Stable O S) (o : 0 ∈ S) (hi : Wide O)
    {x : V} (m : x ∈ S) (n : x ≠ 0) : Nat.card (Shell O x) ≤ Nat.card S := by
  have all (y : Shell O x) : y.val ∈ S := by
    by_cases z : y.val = 0
    · rw [z]; exact o
    refine connected (O := O) hi (fun a b => a ∈ S → b ∈ S) (fun i j => j ∘ i) ?_
      n z y.property.1 y.property.2 m
    intro v a b t h k p e i
    apply s.move t i _ _ ⟨p,e⟩
    · exact fun c => one_ne_zero (h.symm.trans (O.B.flip_zero c))
    rw [O.swap v b,O.swap v a,k,h]
  exact Nat.card_le_card_of_injective (fun y => ⟨y.val,all y⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun z : S => z.val) e))

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V] {Z : Type u} [CommGroup Z] {f : K → Z}
  (l : AdditiveLabel f)
variable [Finite K] (X : Type w) [MulAction (Recognition.Derived O) X]

theorem stability (hi : 5 ≤ finrank K V) :
    Stable P.residual (labels P l X) := by
  constructor
  intro v x y s m p r t
  let B := P.residual.B
  have b : B v y = B v x := by
    change P.residual.B v y = P.residual.B v x
    rw [P.residual.swap y v,P.residual.swap x v,r]
  have n : B v x ≠ 0 := fun h => p (P.residual.B.flip_zero h)
  let a := B.σ.symm (B v x)⁻¹
  have k : B (a • v) x = 1 := by
    rw [B.scale_left,show B.σ a = _ from B.σ.apply_symm_apply _,inv_mul_cancel₀ n]
  have h : B (a • v) y = 1 := by rw [←k,B.scale_left,B.scale_left,b]
  obtain ⟨g,i,j,e⟩ := one_pivot P hi (s.scale a) h k t.1.symm t.2.symm
  let χ := supported P l X ⟨x,m⟩
  obtain ⟨ψ,d⟩ := relocate P χ (f := f) (y := x) (z := y) (weight_apply P l x) i j e
  obtain ⟨u,q⟩ := ψ.property
  refine ⟨u,fun z hz => ?_⟩
  exact (d z _ (spec P z)).symm.trans (MonoidHom.mem_ker.mp (q hz))

end QIso.Supplement.FiveDegree
