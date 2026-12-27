import Supplement.Paired.Degree

/-!
# Two families of dual field parameters

Choose one direction from each pair on the left and one on
the right. The two sides may have different parametrizations.
The central line is the only subgroup required to be embedded.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PairedForms
open Multiplicative Fusion
universe v u w t
variable {G F : Type v} [Group G] [Field F] {I : Type u} {J : Type w}
  {L : Multiplicative F →* G}

structure Blocks (I : Type u) (V : Type v) (L : Multiplicative F →* G) where
  x : I → V → G
  y : I → V → G
  centralX : ∀ i t a, Commute (x i t) (L a)
  centralY : ∀ i t a, Commute (y i t) (L a)
  left : ∀ i j t s, Commute (x i t) (x j s)
  right : ∀ i j t s, Commute (y i t) (y j s)
  off : ∀ i j, i ≠ j → ∀ t s, Commute (x i t) (y j s)

structure Pairs (I : Type u) (L : Multiplicative F →* G) extends Blocks I F L where
  diagonal : ∀ i t s, ⁅x i t,y i s⁆ = L (ofAdd (t*s))

namespace Pairs
variable (D : Pairs I L)

def vectors : I ⊕ I → F → G := Sum.elim D.x D.y

def coefficients (I : Type u) (j : I ⊕ I) (s : F) (i : I ⊕ I) : F :=
  match i,j with
  | .inl a,.inr b => if a = b then s else 0
  | .inr a,.inl b => if a = b then -s else 0
  | .inl _,.inl _ => 0
  | .inr _,.inr _ => 0

theorem bracket (i j : I ⊕ I) (t s : F) :
    ⁅D.vectors i t,D.vectors j s⁆ = L (ofAdd (t * coefficients I j s i)) := by
  have z : L (ofAdd 0) = 1 := map_one L
  rcases i with i|i <;> rcases j with j|j
  · rw [coefficients,mul_zero,z]
    exact (D.left i j t s).commutator_eq
  · rw [coefficients]
    split
    · subst j
      exact D.diagonal i t s
    next h =>
      rw [mul_zero,z]
      exact (D.off i j h t s).commutator_eq
  · rw [coefficients]
    split
    · subst j
      change ⁅D.y i t,D.x i s⁆ = _
      rw [←commutatorElement_inv,D.diagonal,mul_neg,mul_comm t s,←map_inv]
      rfl
    next h =>
      rw [mul_zero,z]
      exact (D.off j i (Ne.symm h) s t).symm.commutator_eq
  rw [coefficients,mul_zero,z]
  exact (D.right i j t s).commutator_eq

def directions (h : Function.Injective L) : Directions (I ⊕ I) F G where
  line := L
  inj := h
  x := D.vectors
  column := coefficients I
  central := by
    rintro (i|i)
    · exact D.centralX i
    exact D.centralY i
  bracket := D.bracket

theorem independent (h : Function.Injective L) : (D.directions h).Independent := by
  rintro (i|i) b
  · refine ⟨.inr i,b,?_,?_⟩
    · simp [directions,coefficients]
    rintro (k|k) n
    · simp [directions,coefficients,show k ≠ i from fun e => n (congrArg Sum.inl e)]
    rfl
  refine ⟨.inl i,-b,?_,?_⟩
  · simp [directions,coefficients]
  rintro (k|k) n
  · rfl
  simp [directions,coefficients,show k ≠ i from fun e => n (congrArg Sum.inr e)]

end Pairs

end QIso.Supplement.PairedForms
