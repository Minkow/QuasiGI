import Supplement.ComponentCount

/-!
# A normal quasisimple subgroup with a small centralizer

This intermediate conclusion has no index or generation hypothesis.
The group order is compared with the realized action only after
the normal quasisimple subgroup has been obtained.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Subgroup Moving Diagonal Index Module
universe v

/-- The bound refers to the centralizer in the whole group. -/
def SectionAt (P : Type v) [Group P] (b : ℕ) : Prop :=
  ∃ R : Subgroup P, R.Normal ∧ Quasi R ∧
    Nat.card (centralizer (R : Set P)) ≤ b

/-- The earlier quadratic interface. -/
def LargeSection (P : Type v) [Group P] (m : ℕ) : Prop := SectionAt P (m^2)

theorem SectionAt.square {P : Type v} [Group P] {m : ℕ} (h : SectionAt P m) :
    LargeSection P m := by
  obtain ⟨R,n,q,c⟩ := h
  exact ⟨R,n,q,c.trans (Nat.le_self_pow (by decide : 2 ≠ 0) m)⟩

namespace Matrix.Frame
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} {A : Frame P K} {f : P →* F} {S : Subgroup F}

theorem centralizer_over_kernel [Finite V] (H R : Subgroup P) :
    Nat.card (centralizer (R : Set P)) ≤ H.index * Nat.card (cut H R) := by
  rw [index_eq_card]
  let D := centralizer (R : Set P)
  apply Index.label_count (cut H R) D.subtype D.subtype_injective (fun x => (x.val : P ⧸ H))
  intro x y e
  exact ⟨QuotientGroup.eq.mp e.symm,D.mul_mem (D.inv_mem y.property) x.property⟩

namespace Projection
variable (B : Projection A f) [Nontrivial V]
include B

theorem derived_cut (sub : S.comap f ≤ A.H) (na : Nonabelian S) [IsSimpleGroup S]
    (onto : Function.Surjective
      ((f.subgroupComap S).comp (inclusion (commutator_le_self (S.comap f))))) :
    cut A.H ⁅S.comap f,S.comap f⁆ ≤ cut A.H (S.comap f) := by
  intro y h
  have cent (s : F) (hs : s ∈ S) : f y * s = s * f y := by
    obtain ⟨u,e⟩ := onto ⟨s,hs⟩
    have z : f u.val = s := congrArg Subtype.val e
    rw [←z,←map_mul,←map_mul,mem_centralizer_iff.mp h.2 u.val u.property]
  have t := B.lift_commute sub h.1 (Diagonal.perfect na) cent
  exact ⟨h.1,mem_centralizer_iff.mpr fun x hx => (t x hx).symm⟩

theorem large_simple_at [Finite V] {b : ℕ}
    (n : S.Normal) (sub : S.comap f ≤ A.H) (na : Nonabelian S) [IsSimpleGroup S]
    (low : A.H.index * Nat.card (cut A.H (S.comap f)) ≤ b) : SectionAt P b := by
  let N := S.comap f
  letI : N.Normal := n.comap f
  let R : Subgroup P := ⁅N,N⁆
  obtain ⟨q,onto⟩ := lift_simple na N (f.subgroupComap S) (B.surj S) (B.central sub)
  refine ⟨R,inferInstance,q,?_⟩
  exact (centralizer_over_kernel A.H R).trans ((Nat.mul_le_mul_left _
    (card_le_of_le (B.derived_cut sub na onto))).trans low)

theorem large_simple [Finite K] [Finite V]
    (n : S.Normal) (sub : S.comap f ≤ A.H) (na : Nonabelian S) [IsSimpleGroup S]
    (low : Nat.card (cut A.H (S.comap f)) ≤ Nat.card V) : LargeSection P (Nat.card V) := by
  have price : A.H.index ≤ Nat.card V := by
    obtain ⟨x,nx⟩ := exists_ne (0 : V)
    exact A.index.trans (Nat.card_le_card_of_injective _ (smul_left_injective K nx))
  apply B.large_simple_at n sub na
  rw [sq]
  exact Nat.mul_le_mul price low

end Projection
end Matrix.Frame
end QIso.Supplement
