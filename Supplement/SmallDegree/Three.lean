import Supplement.SmallDegree.Narrow
import Supplement.SmallDegree.Weights
import Supplement.SmallDegree.Ternary

/-!
# The six-dimensional ternary degree

Short orbits of order at most three cost two nontrivial labels
per three points. Otherwise the large-orbit argument supplies
a plane. The alternating model has a stronger direct bound.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable [Finite K] [Finite V] {X : Type w} [Finite X]
open MulAction

theorem six_three (d : finrank K V = 6) (q : Nat.card K = 3)
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    30 ≤ Nat.card X := by
  have p : (Nat.card K).Prime := by rw [q]; decide
  by_cases a : Flat O
  · have f := flat_odd (by omega) a (prime_odd p (by omega)) ρ k
    rw [q,d] at f
    omega
  have w := width_one (prime_fixed p O.s.σ) a
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  letI := Implementer.finiteLinear K V
  let T := Recognition.Derived O
  let π := QuotientGroup.mk' (Subgroup.center T)
  letI := MulAction.compHom X (ρ.comp π)
  have c : (toPermHom T X).ker ≤ Subgroup.center T := faithful_quotient ρ k
  have e := P.rank
  by_cases b : ∀ x : X, (stabilizer (group P) x).index ≤ 3
  · have h := weighted P (by omega) (Or.inl a) c b (at_least_twenty_one P.residual q (by omega))
    omega
  push_neg at b
  obtain ⟨x,j⟩ := b
  obtain ⟨L,l,S,h,t⟩ := large_labels P (by omega) p x (l := 1) (by rw [q,w]; exact j)
  have f := plane_labels P.residual q (by omega) w l S t
  omega

end QIso.Supplement.SmallDegree
