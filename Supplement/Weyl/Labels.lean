import Supplement.Weyl.Ratios
import Supplement.LinearPair.Squares
import Supplement.Chamber.Scalars

/-!
# Semilinearity without a torus hypothesis

The difference of two squares identity works over every finite field.
It promotes preservation of square multipliers to preservation of all
multipliers. In particular the conclusion covers a root on which the
ambient diagonal group supplies only the squares.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K G : Type v} [Field K] [Group G]

namespace Axis
variable (R : Axis K G)

theorem opposed [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {f : MulAut G} (h : f • R.pos = R.pos) (m : f • R.negRoot = R.negRoot) :
    ∃ u : Kˣ, ∃ σ : K ≃ₐ[ZMod p] K, ∀ x, f (R.X x) = R.X (u*σ x) := by
  obtain ⟨g,i,e,r⟩ := R.coordinates h
  apply R.field_label p i e r
  have sub (x y : K) : g (x-y) = g x - g y :=
    eq_sub_iff_add_eq.mpr (by rw [←r,sub_add_cancel])
  intro x y
  obtain ⟨s,t,k⟩ := SL.difference x
  rw [←k,sub_mul,sub,sub,sub_mul,R.square_law i e m,R.square_law i e m,sub_mul]

theorem opposed_commutator [Finite K] {f g : MulAut G}
    (u : f • R.pos = R.pos) (u' : f • R.negRoot = R.negRoot)
    (v : g • R.pos = R.pos) (v' : g • R.negRoot = R.negRoot) :
    ⁅f,g⁆ ∈ R.scalars := by
  obtain ⟨p,h⟩ := CharP.exists K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  letI := ZMod.algebra K p
  obtain ⟨a,σ,r⟩ := R.opposed p u u'
  obtain ⟨b,τ,s⟩ := R.opposed p v v'
  exact R.commutator_scalar r s

theorem opposed_zero {x : K} (h : Commute (R.X x) (R.Y 1)) : x = 0 := by
  have e := h.eq
  unfold X Y at e
  rw [←map_mul,←map_mul] at e
  have r := congrArg (fun g : SL(2,K) => g.val 0 0) (R.faithful e)
  simpa [upper,lower] using r

theorem opposed_distinct : ¬Commute (R.X 1) (R.Y 1) :=
  fun h => one_ne_zero (R.opposed_zero h)

end Axis
end QIso.Supplement.Hexagon
