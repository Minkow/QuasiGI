import Supplement.Normalizer.LargeSection

/-!
# The centralizer dichotomy

All sections of small algebra dimension admit the same cost bound.
If the dimension exceeds that of the module, the centralizer in the
entire linear kernel is small. The group order then forces the section
to be nonabelian simple. We measure a subgroup by the algebra it
generates together with the scalars. The subgroup itself need not
contain the scalars. No classification of representations is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Socle Diagonal Index Clifford
universe v

section
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} {A : Frame P K} {f : P →* F} {S : Subgroup F}
  [Finite V] [Nontrivial V] [Finite K] [Finite F]

namespace Projection
variable (B : Projection A f)
  (irr : (motion P.subtype ⊤).Irreducible)
  (prim : (motion P.subtype ⊤).Primitive)
  (a : Atom S) (sub : S.comap f ≤ A.H)

include B irr prim a sub

theorem small_cost {Y : Subgroup P} (le : Y ≤ A.H) :
    Nat.card Y ≤ Nat.card K ^ (2 * A.width (S.comap f)) *
      Nat.card (cut Y (S.comap f)) := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  by_cases na : Nonabelian S
  · exact (B.action_bound irr prim a na sub le).1
  exact (B.log_cut a.normal sub le).trans
    (Nat.mul_le_mul_right _ (log_small Nat.card_pos (B.abelian_width a.normal sub na) hq))

omit B [Finite F] in
theorem centralizer_size (large : finrank K V < A.width (S.comap f)) :
    Nat.card (cut A.H (S.comap f)) ≤ Nat.card K ^ finrank K V := by
  have h := (A.consume irr prim (a.normal.comap f) sub
    (D := cut A.H (S.comap f)) inf_le_left inf_le_right).trans (A.width_le _)
  have t : A.width (cut A.H (S.comap f)) ≤ finrank K V := by
    by_contra! b
    exact h.not_gt (by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt large b)
  exact (A.group_order (N := cut A.H (S.comap f)) inf_le_left).trans
    (Nat.pow_le_pow_right Nat.card_pos t)

theorem large_lift (hd : 7 ≤ finrank K V) (big : Nat.card V ^ 7 < Nat.card P)
    (large : finrank K V < A.width (S.comap f)) : LargeSection P (Nat.card V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have eq : Nat.card V = Nat.card K ^ finrank K V := Module.natCard_eq_pow_finrank
  have low := centralizer_size irr prim a sub large
  rw [eq] at big ⊢
  have reject (t : Nat.card A.H ≤ Nat.card K ^ (6 * finrank K V - 1) *
      Nat.card (cut A.H (S.comap f))) : False := discard hq hd A.index big low t
  by_cases na : Nonabelian S
  · by_cases si : IsSimpleGroup S
    · rw [←eq]
      exact B.large_simple a.normal sub na (by rwa [eq])
    exact (reject ((B.action_bound irr prim a na sub le_rfl).2 si)).elim
  have bound := (B.abelian_width a.normal sub na).trans (A.width_le _)
  exact (reject ((B.log_cut a.normal sub le_rfl).trans
    (Nat.mul_le_mul_right _ (log_large Nat.card_pos bound hq hd)))).elim

end Projection
end

variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {P : Subgroup (AddAut V)} (A : Frame P K)

def measure (Y : Subgroup P) := A.width (Y ⊔ A.Z : Subgroup P)

theorem supplement {N : Subgroup P} (sub : N ≤ A.H) :
    A.Z ≤ centralizer (N : Set P) :=
  inf_le_right.trans (centralizer_le sub)

theorem cheaper [Finite V] [Nontrivial V] {Y N : Subgroup P}
    (irr : (motion P.subtype ⊤).Irreducible) (prim : (motion P.subtype ⊤).Primitive)
    (sub : N ≤ A.H) (n : N.Normal) (le : N ≤ Y ⊔ A.Z) :
    A.width N * A.measure (cut Y N) ≤ A.measure Y :=
  A.consume irr prim n le (sup_le_sup_right (show cut Y N ≤ Y from inf_le_left) _)
    (sup_le inf_le_right (A.supplement sub))

variable [Finite V] [Nontrivial V] [Finite K]

theorem step (irr : (motion P.subtype ⊤).Irreducible)
    (prim : (motion P.subtype ⊤).Primitive)
    (dim : 7 ≤ finrank K V) (big : Nat.card V ^ 7 < Nat.card P) (bad : ¬LargeSection P (Nat.card V)) :
    Progress A.H (Nat.card K) (finrank K V) A.measure := by
  let f := QuotientGroup.mk' A.Z
  have B : A.Projection f := ⟨QuotientGroup.mk'_surjective A.Z,QuotientGroup.ker_mk' A.Z⟩
  intro Y n le large
  have nonzero : Y.map f ≠ ⊥ := by
    intro e
    rw [Subgroup.map_eq_bot_iff,B.kernel] at e
    exact large.not_ge ((card_le_of_le e).trans A.card_Z)
  obtain ⟨S,h,a⟩ := atom_inside (n.map f B.onto) nonzero
  have l := comap_mono (f := f) h
  rw [comap_map_eq,B.kernel] at l
  have sub := l.trans (sup_le le (show A.Z ≤ A.H from inf_le_left))
  letI := a.normal.comap f
  refine ⟨cut Y (S.comap f),A.width (S.comap f),normal_inf_normal _ _,inf_le_left.trans le,
    A.at_least_two sub (B.nonscalar a.nonzero),?_,A.cheaper irr prim sub inferInstance l,
    B.small_cost irr prim a sub le⟩
  exact le_of_not_gt (fun t => bad (B.large_lift irr prim a sub dim big t))

include A in
/-- A primitive group above the seventh power has a normal
quasisimple subgroup with centralizer of order at most |V|². -/
theorem seventh (irr : (motion P.subtype ⊤).Irreducible)
    (prim : (motion P.subtype ⊤).Primitive)
    (big : Nat.card V ^ 7 < Nat.card P) : LargeSection P (Nat.card V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have dim : 7 ≤ finrank K V := by
    by_contra! small
    have hd : 0 < finrank K V := finrank_pos
    have h := Nat.mul_le_mul A.index (A.group_order (N := A.H) le_rfl)
    rw [index_mul_card,←pow_succ'] at h
    rw [Module.natCard_eq_pow_finrank (K := K),←pow_mul] at big
    apply big.not_ge (h.trans (Nat.pow_le_pow_right Nat.card_pos ?_))
    have w := A.width_le A.H
    nlinarith
  by_contra bad
  have step := A.step irr prim dim big bad
  rw [Module.natCard_eq_pow_finrank (K := K)] at big
  exact large_step_required Finite.one_lt_card dim inferInstance A.index
    (A.width_le _) (fun _ _ => A.width_pos _) step big

end QIso.Supplement.Matrix.Frame
