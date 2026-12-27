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

omit irr prim [Finite V] [Finite F] in
/-- With just two scalars each conjugation character is trivial.
The whole lift would then be scalar, contrary to the choice of atom. -/
theorem abelian_field (ab : ¬Nonabelian S) : 3 ≤ Nat.card K := by
  by_contra! low
  have sz : 2 ≤ Nat.card K := Finite.one_lt_card
  haveI : Subsingleton Kˣ := (Nat.card_eq_one_iff_unique.mp
    (show Nat.card Kˣ = 1 by rw [Nat.card_units]; omega)).1
  apply B.nonscalar a.nonzero
  intro y hy
  apply A.center_le_Z (a.normal.comap f) sub hy
  have m : ∀ s ∈ S, f y * s = s * f y := by
    intro s hs
    exact congrArg Subtype.val (show (⟨f y,hy⟩ : S) * ⟨s,hs⟩ = ⟨s,hs⟩ * ⟨f y,hy⟩ from
      by_contra fun e => ab ⟨⟨f y,hy⟩,⟨s,hs⟩,e⟩)
  obtain ⟨χ,h⟩ := B.character sub (sub hy) m
  have one (s : S) : χ s = 1 :=
    congrArg Units.val (Subsingleton.elim (χ.toHomUnits s) 1)
  intro x hx
  apply Subtype.ext
  apply AddEquiv.ext
  intro v
  exact (show y.val (x.val v) = x.val (y.val v) from by
    simpa only [one,one_smul] using h ⟨x,hx⟩ v).symm

theorem small_cost {Y : Subgroup P} (le : Y ≤ A.H) :
    Nat.card Y ^ 2 ≤ Nat.card K ^ (3 * A.width (S.comap f)) *
      Nat.card (cut Y (S.comap f)) ^ 2 := by
  by_cases na : Nonabelian S
  · exact (B.action_bound irr prim a na sub le).1
  have sqr := Nat.pow_le_pow_left (B.log_cut a.normal sub le) 2
  rw [mul_pow] at sqr
  exact sqr.trans (Nat.mul_le_mul_right _ (log_small Nat.card_pos
    (B.abelian_width a.normal sub na) (B.abelian_field a sub na)))

omit B [Finite F] in
/-- The strict gap of one algebra dimension pays for the field
automorphisms when passing from the linear kernel to the full group. -/
theorem centralizer_room (large : finrank K V < A.width (S.comap f)) :
    Nat.card K * Nat.card (cut A.H (S.comap f)) ≤ Nat.card K ^ finrank K V := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have h := (A.consume irr prim (a.normal.comap f) sub
    (D := cut A.H (S.comap f)) inf_le_left inf_le_right).trans (A.width_le _)
  have t : A.width (cut A.H (S.comap f)) < finrank K V := by
    by_contra! b
    exact h.not_gt (by
      rw [sq]
      exact (Nat.mul_lt_mul_of_pos_right large finrank_pos).trans_le (Nat.mul_le_mul_left _ b))
  apply (Nat.mul_le_mul_left _ (A.group_order (N := cut A.H (S.comap f)) inf_le_left)).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right Nat.card_pos t

theorem large_lift (hd : 4 ≤ finrank K V) (big : Nat.card V ^ 4 < 4 * Nat.card P)
    (large : finrank K V < A.width (S.comap f)) : SectionAt P (Nat.card V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have eq : Nat.card V = Nat.card K ^ finrank K V := Module.natCard_eq_pow_finrank
  have cap := (A.consume irr prim (a.normal.comap f) sub
    (D := cut A.H (S.comap f)) inf_le_left inf_le_right).trans (A.width_le _)
  have room := centralizer_room irr prim a sub large
  rw [eq] at big ⊢
  by_cases na : Nonabelian S
  · by_cases si : IsSimpleGroup S
    · rw [←eq]
      exact B.large_simple_at a.normal sub na
        ((Nat.mul_le_mul_right _ A.index).trans (room.trans_eq eq.symm))
    exact (discard Finite.one_lt_card hd large cap A.twist_budget big
      (A.group_order (N := cut A.H (S.comap f)) inf_le_left)
      ((B.action_bound irr prim a na sub le_rfl).2 si)
      (B.small_cost irr prim a sub le_rfl)).elim
  have bound := B.abelian_width a.normal sub na
  have cost := B.log_cut a.normal sub (le_refl A.H)
  have final := log_large Nat.card_pos bound (B.abelian_field a sub na) hd large cap
    (A.width_pos _)
  have price := Nat.mul_le_mul A.twist_budget (cost.trans
    (Nat.mul_le_mul_left _ (A.group_order (N := cut A.H (S.comap f)) inf_le_left)))
  rw [Nat.mul_assoc,index_mul_card] at price
  exact (big.not_ge (price.trans (final.trans_eq (by rw [←pow_mul,mul_comm 4])))).elim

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
    (dim : 4 ≤ finrank K V) (big : Nat.card V ^ 4 < 4 * Nat.card P) (bad : ¬SectionAt P (Nat.card V)) :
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
/-- A primitive group of order greater than |V|⁴/4 has a normal
quasisimple subgroup with centralizer of order at most |V|. -/
theorem quarter (irr : (motion P.subtype ⊤).Irreducible)
    (prim : (motion P.subtype ⊤).Primitive)
    (big : Nat.card V ^ 4 < 4 * Nat.card P) : SectionAt P (Nat.card V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have dim : 4 ≤ finrank K V := by
    by_contra! small
    have hd : 0 < finrank K V := finrank_pos
    have h := Nat.mul_le_mul A.twist_budget (A.group_order (N := A.H) le_rfl)
    rw [Nat.mul_assoc,index_mul_card,←pow_add] at h
    rw [Module.natCard_eq_pow_finrank (K := K),←pow_mul] at big
    apply big.not_ge (h.trans (Nat.pow_le_pow_right Nat.card_pos ?_))
    have w := A.width_le A.H
    nlinarith
  by_contra bad
  have step := A.step irr prim dim big bad
  rw [Module.natCard_eq_pow_finrank (K := K)] at big
  exact large_step_required Finite.one_lt_card dim inferInstance A.twist_budget
    (A.width_le _) (fun _ _ => A.width_pos _) step big

include A in
theorem fourth (irr : (motion P.subtype ⊤).Irreducible)
    (prim : (motion P.subtype ⊤).Primitive)
    (big : Nat.card V ^ 4 < Nat.card P) : SectionAt P (Nat.card V) :=
  A.quarter irr prim (by omega)

end QIso.Supplement.Matrix.Frame
