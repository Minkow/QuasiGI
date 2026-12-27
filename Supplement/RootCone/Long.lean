import Supplement.RootCone.Signs

/-!
# The four pairs with a common product law

Conjugate the first string by the signed permutations.
The center is fixed pointwise, so each transported product
uses the same identification of the central parameter.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Multiplicative PairedForms

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P)

structure Family (T : Data P) where
  line : Multiplicative F →* G
  full : line.range = T.center
  transitive : PairedForms.Transitive line
  scale : ∀ (a : Fˣ) (t : F), MulAut.conj ((P.axis A).scale a) (line (ofAdd t)) =
    line (ofAdd (a*t))
  pairs : Pairs LongPair.Index line
  first : ∀ i t, pairs.x i t ∈ T.U (LongPair.left i)
  second : ∀ i t, pairs.y i t ∈ T.U (LongPair.right i)

variable (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include h p

theorem family : Nonempty T.Family := by
  have k : 1 < Nat.card (T.U V.mate) := by rw [T.seed_size h]; exact Finite.one_lt_card
  letI := Finite.one_lt_card_iff_nontrivial.mp k
  obtain ⟨b,n⟩ := exists_ne (1 : T.U V.mate)
  have a : b.val ≠ 1 := fun e => n (Subtype.ext e)
  let q := T.seed h p
  let L := q.line b.property
  let g (i : LongPair.Index) := RootSystem.word P (LongPair.word i)
  let X (i : LongPair.Index) (t : F) := MulAut.conj (g i) ((P.axis A).X t)
  let Y (i : LongPair.Index) (t : F) := MulAut.conj (g i) (q.partner b.property t)
  have f (i : LongPair.Index) (t : F) : X i t ∈ T.U (LongPair.left i) := by
    have u : (P.axis A).X t ∈ T.U (V.e A) := (T.pos A).ge ((P.axis A).X_mem t)
    exact (T.transport (LongPair.word i) V.first_layer.pos.1).le (move_intro _ u)
  have s (i : LongPair.Index) (t : F) : Y i t ∈ T.U (LongPair.right i) :=
    (T.transport (LongPair.word i) V.mate_layer.pos.1).le
      (move_intro _ (q.partner_mem b.property t))
  have z (t : Multiplicative F) : L t ∈ T.center := q.member b.property t.toAdd
  have d (i : LongPair.Index) (t r : F) : ⁅X i t,Y i r⁆ = L (ofAdd (t*r)) := by
    unfold X Y
    rw [←map_commutatorElement,q.product]
    exact T.silent (LongPair.allowed i) (z _)
  refine ⟨L,q.full b.property a (T.center_size h),q.transitive b.property a,q.scale b.property,
    { x := X, y := Y, centralX := ?_, centralY := ?_, left := ?_, right := ?_, off := ?_,
      diagonal := d },f,s⟩
  · exact fun i t u => (StringLaw.quiet (T.central (LongPair.x i).pos) (z u) (f i t)).symm
  · exact fun i t u => (StringLaw.quiet (T.central (LongPair.y i).pos) (z u) (s i t)).symm
  · exact fun i j t u => StringLaw.quiet
      (T.off h p (LongPair.x i) (LongPair.x j) (LongPair.away i j)) (f i t) (f j u)
  · exact fun i j t u => StringLaw.quiet
      (T.off h p (LongPair.y i) (LongPair.y j) (LongPair.apart i j)) (s i t) (s j u)
  exact fun i j e t u => StringLaw.quiet
    (T.off h p (LongPair.x i) (LongPair.y j) (fun m => e (LongPair.match_index m))) (f i t) (s j u)

end Data

end QIso.Supplement.TwoLengths
