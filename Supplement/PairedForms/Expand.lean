import Supplement.PairedForms.Trace

/-!
# Splitting the twisted pairs over the fixed field

The commutator formula is used only at parameters whose trace
pairing lands in the base field. The construction of the dual
lists itself proves that condition at all the required points.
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
variable {K : Type v} [Field K] (D : Blocks I K L) (T : Involution F K)

def TraceLaw : Prop := ∀ i t s b, T.form t s = T.base b → ⁅D.x i t,D.y i s⁆ = L (ofAdd b)

def doubled (h : D.TraceLaw T) : Pairs (I × Bool) L := by
  apply D.expand T.X T.Y
  · exact fun i j t s => h i _ _ _ (T.same j t s)
  intro i j k n t s
  have e := h i _ _ _ (T.off n t s)
  exact commutatorElement_eq_one_iff_commute.mp (e.trans (map_one L))

theorem Apart.doubled {E : Blocks J F L} {D : Blocks I K L}
    (b : E.Apart D) {T : Involution F K} (h : D.TraceLaw T) :
    E.Apart (D.doubled T h).toBlocks :=
  ⟨fun _ _ _ _ => b.xx _ _ _ _,fun _ _ _ _ => b.xy _ _ _ _,
    fun _ _ _ _ => b.yx _ _ _ _,fun _ _ _ _ => b.yy _ _ _ _⟩

theorem Apart.scalar {E : Blocks J F L} {D : Blocks I F L}
    (b : E.Apart D) {c : F} (n : c ≠ 0)
    (h : ∀ i t s, ⁅D.x i t,D.y i s⁆ = L (ofAdd (c*t*s))) :
    E.Apart (D.scalar n h).toBlocks :=
  ⟨fun _ _ _ _ => b.xx _ _ _ _,fun _ _ _ _ => b.xy _ _ _ _,
    fun _ _ _ _ => b.yx _ _ _ _,fun _ _ _ _ => b.yy _ _ _ _⟩

end Blocks

end QIso.Supplement.PairedForms
