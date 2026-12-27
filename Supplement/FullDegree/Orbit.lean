import Supplement.FullDegree.Fixing
import Supplement.FullDegree.Binary
import Supplement.Index.Generators

/-!
# The character orbit in an arbitrary permutation action

Distinct vectors on the same level give distinct characters trivial
on some point stabilizer. The zero vector, if present,
corresponds to the trivial character. Counting these characters bounds the
degree, independently of primitivity or transitivity.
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
variable [Finite V] [Finite K] {X : Type w} [MulAction (Derived O) X]
  {Z : Type u} [CommGroup Z]
open Index

omit [Finite K] in
theorem relocate (χ : Support (group P) X Z) {f : K → Z} {y z : R}
    (r : ∀ (g : group P) (w : R), Param P g.val w → χ.val g = f (O.B y.val w.val))
    {g : Derived O} (a : g.val P.u = P.u) (b : g.val P.v = P.v) (e : g.val z.val = y.val) :
    ∃ ψ : Support (group P) X Z, ∀ (j : group P) (v : R), Param P j.val v →
      ψ.val j = f (O.B z.val v.val) := by
  have norm (k : Derived O) (hk : k ∈ group P) : g*k*g⁻¹ ∈ group P := by
    obtain ⟨u,s⟩ := data P ⟨k,hk⟩
    exact ⟨_,conjugate P a b s⟩
  obtain ⟨ψ,t⟩ := pull (H := group P) g norm χ
  refine ⟨ψ,fun j v s => ?_⟩
  let k : group P := ⟨_,norm j.val j.property⟩
  have u := r k _ (conjugate P a b s)
  have w : O.B y.val (g.val v.val) = O.B z.val v.val := by
    rw [←e,(inside O g.property).1]
  exact (t j k rfl).trans (u.trans (congrArg f w))

theorem move_support (hi : 6 ≤ finrank K V)
    (χ : Support (group P) X Z) {f : K → Z} (l : AdditiveLabel f)
    (y : R) (nz : y ≠ 0)
    (r : ∀ (g : group P) (w : R), Param P g.val w → χ.val g = f (O.B y.val w.val)) :
    ∀ z : Shell P.residual y,
    ∃ ψ : Support (group P) X Z, ∀ (j : group P) (v : R), Param P j.val v →
      ψ.val j = f (O.B z.val.val v.val) := by
  intro z
  by_cases u : z.val = 0
  · obtain ⟨x,_⟩ := χ.property
    refine ⟨⟨1,x,fun _ _ => rfl⟩,fun _ v _ => ?_⟩
    have l0 : f 0 = 1 := mul_left_cancel
      (show f 0 * f 0 = f 0 * 1 by rw [←l,zero_add,mul_one])
    rw [u,Submodule.coe_zero,O.B.zero_left,l0]
    rfl
  obtain ⟨g,a,b,e⟩ := reach P hi nz ⟨z.val,u,z.property⟩
  exact relocate P χ (f := f) (y := y) (z := z.val) r a b e

theorem shell_support (hi : 6 ≤ finrank K V) [Finite Z]
    (χ : Support (group P) X Z) {f : K → Z} (l : AdditiveLabel f)
    (m : ∃ a, f a ≠ 1) (y : R) (nz : y ≠ 0)
    (r : ∀ (g : group P) (w : R), Param P g.val w → χ.val g = f (O.B y.val w.val)) :
    Nat.card (Shell P.residual y) ≤ Nat.card (Support (group P) X Z) := by
  choose j e using move_support P hi χ l y nz r
  have inj : Function.Injective j := by
    intro z w u
    apply Subtype.ext
    apply separates P.residual l m
    intro v
    obtain ⟨a,b⟩ := exists_param P (by omega) v
    exact (e z a v b).symm.trans (u ▸ e w a v b)
  letI := Implementer.finiteLinear K V
  letI : Finite (group P →* Z) := Index.finiteHom
  exact Nat.card_le_card_of_injective j inj

theorem orbit (hi : 6 ≤ finrank K V) [Finite Z] [Finite X]
    (c : PrimeLine Z) (χ : Support (group P) X Z) {f : K → Z} (l : AdditiveLabel f)
    (m : ∃ a, f a ≠ 1) (y : R) (nz : y ≠ 0)
    (r : ∀ (g : group P) (w : R), Param P g.val w → χ.val g = f (O.B y.val w.val)) :
    Nat.card (Shell P.residual y) ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  exact (shell_support P hi χ l m y nz r).trans (support_bound (group P) X c)

theorem level (hi : 6 ≤ finrank K V) [Finite Z] [Finite X]
    (c : PrimeLine Z) (χ : Support (group P) X Z) (a : Constant P χ.val) (n : χ.val ≠ 1) :
    ∃ y : R, y ≠ 0 ∧ Nat.card (Shell P.residual y) ≤ Nat.card X := by
  obtain ⟨f,l,m,y,nz,r⟩ := vector P (.inl (by omega)) χ.val a c n
  exact ⟨y,nz,orbit P hi c χ l m y nz r⟩

end QIso.Supplement.FullDegree
