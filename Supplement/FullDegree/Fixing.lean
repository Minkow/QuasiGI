import Supplement.FullDegree.Levels
import Supplement.FullDegree.Factor
import Supplement.FullDegree.Connectivity

/-!
# Moving a parameter while fixing the hyperbolic plane

Use a chain of translations with pivots in the perpendicular
complement. The construction needs only four residual coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

variable (P : Pair O)
local notation "R" => P.part.rest

theorem stay {g : V ≃ₗ[K] V} (e : g ∈ fullGroup O) (a : g P.u = P.u) (b : g P.v = P.v) (v : R) :
    g v.val ∈ P.part.rest := by
  apply (P.part.orth _).mpr
  intro d
  have l : O.B P.u (g v.val) = 0 := by rw [←a,e.1,left P]
  have k : O.B P.v (g v.val) = 0 := by rw [←b,e.1,right P]
  change O.B (d.1 • P.u + d.2 • P.v) (g v.val) = 0
  rw [O.B.add_left,O.B.scale_left,O.B.scale_left,l,k,mul_zero,mul_zero,zero_add]

theorem conjugate {g k : Derived O} (a : g.val P.u = P.u) (b : g.val P.v = P.v)
    {z : R} (m : Param P k z) : Param P (g*k*g⁻¹) ⟨g.val z.val,stay P (inside O g.property) a b z⟩ := by
  obtain ⟨c,s⟩ := m
  have e := s.conj (inside O g.property)
  rw [a] at e
  exact ⟨c,e⟩

theorem one_pivot [Finite V] [Finite K] (hi : 5 ≤ finrank K V)
    {v a b : R} (s : Singular P.residual v) (h : P.residual.B v a = 1)
    (k : P.residual.B v b = 1) (t : P.residual.B b b = P.residual.B a a)
    (e : P.residual.q b = P.residual.q a) :
    ∃ g : Derived O, g.val P.u = P.u ∧ g.val P.v = P.v ∧ g.val a.val = b.val := by
  obtain ⟨g,m,j,r⟩ := Simplicity.at_pivot (O := O) (.inl (by omega))
    (show Singular O v.val from s) (y := a.val) (z := b.val) h k t e
  refine ⟨⟨g,Simplicity.contained O m⟩,j _ (O.B.flip_zero (left P v)) ?_,
    j _ (O.B.flip_zero (right P v)) ?_,r⟩
  · rw [O.B.flip_zero (left P b),O.B.flip_zero (left P a)]
  rw [O.B.flip_zero (right P b),O.B.flip_zero (right P a)]

theorem reach [Finite V] [Finite K] (hi : 6 ≤ finrank K V) {y : R} (n : y ≠ 0)
    (z : Level P.residual y) :
    ∃ g : Derived O, g.val P.u = P.u ∧ g.val P.v = P.v ∧ g.val z.val.val = y.val := by
  let L (x y : R) := ∃ g : Derived O, g.val P.u = P.u ∧ g.val P.v = P.v ∧ g.val x.val = y.val
  refine connected (O := P.residual) (Or.inl (by rw [P.rank] at hi; omega)) L ?_ ?_
    z.property.1 n z.property.2.1.symm z.property.2.2.symm
  · rintro a b c ⟨g,p,q,r⟩ ⟨f,l,k,i⟩
    exact ⟨f*g,(congrArg f.val p).trans l,(congrArg f.val q).trans k,(congrArg f.val r).trans i⟩
  exact fun s h k t e => one_pivot P (by omega) s h k t e

end QIso.Supplement.FullDegree
