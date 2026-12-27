import Supplement.RootSystem.Chart
import Supplement.MixedPair.Scales

/-!
# Simultaneous multipliers on the simple pairs

The multipliers may lie in different fields. The reciprocal
weight on the other side suffices to conjugate a diagonal
through a reflection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

section One
variable {L : Type v} [Field L] {X : Axis L G} {g : G} {c : Lˣ}

theorem inverse_weight (a : Weight X g c) : Weight X g⁻¹ c⁻¹ := by
  constructor
  · intro t
    apply (MulAut.conj g).injective
    rw [←MulAut.mul_apply,←map_mul,mul_inv_cancel,map_one,a.pos,←mul_assoc,Units.mul_inv,one_mul]
    rfl
  intro t
  apply (MulAut.conj g).injective
  rw [←MulAut.mul_apply,←map_mul,mul_inv_cancel,map_one,a.neg,inv_inv,←mul_assoc,
    Units.inv_mul,one_mul]
  rfl

theorem stable (a : Weight X g c) (s : Bool) : move g (Pin.side X s) = Pin.side X s := by
  have sub {h : G} {b : Lˣ} (v : Weight X h b) : move h (Pin.side X s) ≤ Pin.side X s := by
    cases s
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,(v.neg x).symm⟩
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(v.pos x).symm⟩
  refine le_antisymm (sub a) ?_
  have h := move_le g (sub (inverse_weight a))
  rwa [←move_mul,mul_inv_cancel,move_one] at h

end One

def torus (P : Frame I K G) : Subgroup G where
  carrier := {g | ∀ i, ∃ a : (K i)ˣ, Weight (P.axis i) g a}
  one_mem' i := ⟨1,by
    constructor <;> intro x <;> simp only [map_one,inv_one,Units.val_one,one_mul] <;> rfl⟩
  mul_mem' := by
    intro g h m n i
    obtain ⟨a,u⟩ := m i
    obtain ⟨b,v⟩ := n i
    exact ⟨a*b,MixedPair.combine u v⟩
  inv_mem' := by
    intro g h i
    obtain ⟨a,u⟩ := h i
    exact ⟨a⁻¹,inverse_weight u⟩

theorem multiplier {g : G} (a : g ∈ torus P) (i : I) :
    ∃ b : (K i)ˣ, Weight (P.axis i) g b := a i

theorem positive_fixed {g : G} (a : g ∈ torus P) (i : I) :
    move g (P.pos i) = P.pos i := stable (multiplier a i).choose_spec true

theorem negative_fixed {g : G} (a : g ∈ torus P) (i : I) :
    move g (P.neg i) = P.neg i := stable (multiplier a i).choose_spec false

namespace Chart
variable (D : Chart P R)

include D

theorem scale (i : I) (a : (K i)ˣ) : (P.axis i).scale a ∈ torus P := D.scales i a

theorem conjugate (i : I) {g : G} (m : g ∈ torus P) :
    MulAut.conj (P.axis i).s g ∈ torus P := by
  obtain ⟨a,u⟩ := multiplier m i
  rw [u.through]
  exact (torus P).mul_mem (D.scale _ _) m

theorem fixes (x : R) {g : G} (h : g ∈ torus P) : move g (D.A x) = D.A x := by
  revert g
  refine D.reduce (m := fun y => ∀ {g : G}, g ∈ torus P → move g (D.A y) = D.A y) ?_ ?_ x
  · intro i g h
    rw [D.plus,positive_fixed h]
  intro y i a ih g h
  have k := ih (D.conjugate i h)
  rw [←D.upper i y a,MulAut.conj_apply,move_mul,move_inv,move_mul] at k
  exact smul_left_cancel (MulAut.conj (P.axis i).s) k

end Chart

end QIso.Supplement.RootSystem
