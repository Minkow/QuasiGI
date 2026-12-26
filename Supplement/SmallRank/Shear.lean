import Supplement.SmallRank.Scale
import Supplement.LowPolar.Levi

/-!
# A short root by a diagonal commutator

A fixed scalar different from one scales the short-root parameter.
Using the full isometry group for the commutator avoids any need for
a third hyperbolic pair.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open LowPolar Trim Overlap Hyperbolic Parabolic
open PolarPair
variable (P : Pair O)

theorem short [Finite V] {a : Kˣ} (fix : O.s.σ a = (a : K)) (ne : (a : K) ≠ 1)
    {z : V} (s : Recognition.Singular O z) (p : O.B P.u z = 0) (q : O.B P.v z = 0) :
    HasShort (Recognition.Derived O) O P.u z := by
  let c := ((a : K) - 1)⁻¹
  have m : Recognition.Singular O P.u := ⟨P.uu,P.qu⟩
  have u : O.B P.u (c • z) = 0 := by rw [O.B.scale,p,mul_zero]
  have v : O.B P.v (c • z) = 0 := by rw [O.B.scale,q,mul_zero]
  obtain ⟨g,k⟩ := Recognition.root m (s.scale c) u
  obtain ⟨r,b⟩ := Recognition.root m s p
  have f := preserve P a fix
  have t := Short.conj (show Short O P.u (c • z) g.val from k) f
  rw [LowPolar.first,axis_perp P a _ u v] at t
  have l := t.scale
  have w : (a : K) * c = 1+c := by
    have d := mul_inv_cancel₀ (sub_ne_zero.mpr ne)
    rw [sub_mul,one_mul] at d
    exact sub_eq_iff_eq_add.mp d
  rw [fix,smul_smul,w,add_smul,one_smul] at l
  have h := Short.mul (show Short O P.u z r.val from b) k m p u
    (by rw [O.B.scale,s.1,mul_zero])
  have e : axis P a * g.val * (axis P a)⁻¹ = r.val * g.val :=
    LinearEquiv.ext (fun x => (l x).trans (h x).symm)
  have j := Subgroup.commutator_mem_commutator f g.property
  rw [commutatorElement_def,e,mul_inv_cancel_right] at j
  exact ⟨_,j,b⟩

theorem fixed_room [Finite K] (O : Model K V) (large : 4 < Nat.card K) :
    1 < Nat.card (fixedUnits O.s) := by
  by_contra! h
  exact large.not_ge ((field_square O.s).trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ h) _).trans (by decide)))

theorem nontrivial_fixed [Finite K] (t : 1 < Nat.card (fixedUnits O.s)) :
    ∃ a : Kˣ, O.s.σ a = (a : K) ∧ (a : K) ≠ 1 := by
  letI := Finite.one_lt_card_iff_nontrivial.mp t
  obtain ⟨a,h⟩ := exists_ne (1 : fixedUnits O.s)
  exact ⟨a.val,(divU_iff _ _).mp a.property,fun e => h (Subtype.ext (Units.ext e))⟩

end QIso.Supplement.SmallRank
