import Supplement.Unital.Moving
import Supplement.FiveDegree.Width

/-!
# Central characters for the unitary four-space

A scalar translation is visible modulo the center since it fixes
a nonzero vector. The complementary plane has size q squared,
where q is the size of the full field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {T : Type w} [Group T]

open FullDegree PolarPair Hyperbolic SmallDegree Unital
variable [Finite K] [Finite V] (P : Pair O)

def root (hi : PolarRange O) (q : 2 < Nat.card K) (t : Twisted O.s) :
    RootGroup O where
  pair := P
  parameters := by
    refine Or.inr ⟨by have := hi.dim; omega,q,Or.inl ?_⟩
    intro f
    obtain ⟨x,n⟩ := t
    exact n (identity P f x)
  twist := t
  scale := by
    intro a n
    obtain ⟨g,h,l⟩ := Simplicity.singular hi (nz_u P) (smul_ne_zero n (nz_u P))
      (singular_u P) ((singular_u P).scale a)
    exact ⟨g,Simplicity.contained O h,l⟩

local notation "U" => FullDegree.group P
local notation "Z₀" => MonoidHom.ker (projection P)

theorem faithful (hi : PolarRange O) {g : U} (m : g.val ∈ Subgroup.center (Recognition.Derived O)) :
    g = 1 := by
  obtain ⟨a,e⟩ := ((separated_range O hi).center_iff_scalar g.val).mp m
  obtain ⟨z,t,s⟩ := data P g
  have p := s.fixes P.uu (O.B.flip_zero (left P z))
  have u : a = 1 := smul_left_injective K (nz_u P)
    ((e P.u).symm.trans (p.trans (one_smul K _).symm))
  refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))
  exact (e x).trans (by rw [u,one_smul]; rfl)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1400000 in
include P in
theorem unitary_degree (d : finrank K V = 4) (q : 2 < Nat.card K) (t : Twisted O.s)
    {X : Type w} [Finite X] (ρ : Projectivization (fullGroup O) →* Equiv.Perm X)
    (i : Function.Injective ρ) :
    (width O-1) * Nat.card K ≤ Nat.card X := by
  have hi : PolarRange O := .inr ⟨d,.inl t,q⟩
  let A := root P hi q t
  letI := Implementer.finiteLinear K V
  let π := QuotientGroup.mk' (Subgroup.center (Recognition.Derived O))
  letI := MulAction.compHom X (ρ.comp π)
  have l : 1 < Nat.card Z₀ := by
    have b : Nat.card Z₀ = width O := A.scalar_order
    rw [b]
    by_contra! r
    exact q.not_ge ((FiveDegree.width_square P t).le.trans
      ((Nat.pow_le_pow_left r 2).trans (by decide)))
  letI : Nontrivial Z₀ := Finite.one_lt_card_iff_nontrivial.mp l
  obtain ⟨z,n⟩ := exists_ne (1 : Z₀)
  have w : ∃ x : X, z • x ≠ x := by
    by_contra! m
    apply n
    apply Subtype.ext
    apply faithful P hi
    apply (QuotientGroup.eq_one_iff _).mp
    apply i
    rw [map_one]
    exact Equiv.ext m
  obtain ⟨x,b⟩ := w
  have p : finrank K P.part.rest = 2 := by have := P.rank; omega
  have e : Nat.card K ^ finrank K P.part.rest = Nat.card K ^ 2 := by rw [p]
  exact A.moving e x (fun m => b (show z ∈ MulAction.stabilizer Z₀ x from
    m.ge (Subgroup.mem_top z)))

end QIso.Supplement.RankTwo
