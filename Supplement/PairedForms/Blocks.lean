import Supplement.PairedForms.Pairs

/-!
# Expanding blocks and joining commuting families

A pair of dual parameter lists suffices inside a block. The maps
into the group need not be injective on arbitrary parameters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PairedForms
open Multiplicative Fusion
universe v u w t
variable {G F : Type v} [Group G] [Field F] {I : Type u} {J : Type w}
  {L : Multiplicative F →* G}

namespace Blocks
variable {V : Type v} (D : Blocks I V L)

def expand (a b : J → F → V)
    (same : ∀ i j t s, ⁅D.x i (a j t),D.y i (b j s)⁆ = L (ofAdd (t*s)))
    (across : ∀ i j k, j ≠ k → ∀ t s, Commute (D.x i (a j t)) (D.y i (b k s))) :
    Pairs (I × J) L where
  x i t := D.x i.1 (a i.2 t)
  y i t := D.y i.1 (b i.2 t)
  centralX _ _ _ := D.centralX _ _ _
  centralY _ _ _ := D.centralY _ _ _
  left _ _ _ _ := D.left _ _ _ _
  right _ _ _ _ := D.right _ _ _ _
  off := by
    rintro ⟨i,j⟩ ⟨k,l⟩ n t s
    by_cases e : i = k
    · subst k
      exact across _ _ _ (fun h => n (Prod.ext rfl h)) _ _
    exact D.off _ _ e _ _
  diagonal i t s := same i.1 i.2 t s

def scalar {c : F} (P : Blocks I F L) (n : c ≠ 0)
    (h : ∀ i t s, ⁅P.x i t,P.y i s⁆ = L (ofAdd (c*t*s))) :
    Pairs I L where
  x := P.x
  y i s := P.y i (s/c)
  centralX := P.centralX
  centralY _ _ _ := P.centralY _ _ _
  left := P.left
  right _ _ _ _ := P.right _ _ _ _
  off i j b _ _ := P.off i j b _ _
  diagonal := by
    intro i t s
    rw [h,mul_comm c t,mul_assoc,mul_div_cancel₀ _ n]

structure Apart {W : Type v} (E : Blocks J W L) : Prop where
  xx : ∀ i j t s, Commute (D.x i t) (E.x j s)
  xy : ∀ i j t s, Commute (D.x i t) (E.y j s)
  yx : ∀ i j t s, Commute (D.y i t) (E.x j s)
  yy : ∀ i j t s, Commute (D.y i t) (E.y j s)

end Blocks

namespace Pairs
variable (D : Pairs I L) (E : Pairs J L)

def join (a : D.toBlocks.Apart E.toBlocks) : Pairs (I ⊕ J) L where
  x := Sum.elim D.x E.x
  y := Sum.elim D.y E.y
  centralX := by
    rintro (i|j)
    · exact D.centralX i
    exact E.centralX j
  centralY := by
    rintro (i|j)
    · exact D.centralY i
    exact E.centralY j
  left := by
    rintro (i|i) (j|j) t s
    · exact D.left _ _ _ _
    · exact a.xx _ _ _ _
    · exact (a.xx _ _ _ _).symm
    exact E.left _ _ _ _
  right := by
    rintro (i|i) (j|j) t s
    · exact D.right _ _ _ _
    · exact a.yy _ _ _ _
    · exact (a.yy _ _ _ _).symm
    exact E.right _ _ _ _
  off := by
    rintro (i|i) (j|j) n t s
    · exact D.off _ _ (fun h => n (congrArg Sum.inl h)) _ _
    · exact a.xy _ _ _ _
    · exact (a.yx _ _ _ _).symm
    exact E.off _ _ (fun h => n (congrArg Sum.inr h)) _ _
  diagonal := by
    rintro (i|j) t s
    · exact D.diagonal _ _ _
    exact E.diagonal _ _ _

end Pairs

end QIso.Supplement.PairedForms
