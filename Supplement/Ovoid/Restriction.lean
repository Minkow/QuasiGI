import Supplement.Ovoid.Pairing

/-!
# From an invariant to the pair stabilizer

Once infinity is fixed, comparing each finite point to infinity
makes the point multiplier constant on the chart. Fixing zero as
well recovers the norm with that same similarity factor.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Perm Subgroup
universe v
variable {X A : Type v} [Zero X] [Group A]

namespace Ovoid
variable {C : Ovoid X A} {K : Type v} [Field K]

omit [Zero X] in
theorem on_chart {g : Perm (Option X)} (a : g none = none) (p : X) :
    g (some p) = some (g.removeNone p) := by
  apply Eq.symm
  refine Equiv.removeNone_some g ?_
  cases e : g (some p) with
  | none => exact (Option.some_ne_none _ (g.injective (e.trans a.symm))).elim
  | some q => exact ⟨q,rfl⟩

namespace Pairing
variable (B : C.Pairing K) {g : Perm (Option X)}

theorem similarity (m : g ∈ C.group) (a : g none = none) :
    ∃ d : K, d ≠ 0 ∧ ∀ p q, B.gap (g.removeNone p) (g.removeNone q) = d * B.gap p q := by
  obtain ⟨c,n,f,l,r⟩ := B.invariant m
  have j (p : X) : c * f none * f (some p) = 1 := by
    have b := r none (some p)
    rw [a,on_chart a,kernel,kernel,mul_one,←mul_assoc] at b
    exact b.symm
  have u (p : X) : f (some p) = f (some 0) :=
    mul_left_cancel₀ (mul_ne_zero n (l none)) ((j p).trans (j 0).symm)
  refine ⟨c*(f (some 0)*f (some 0)),mul_ne_zero n (mul_ne_zero (l _) (l _)),fun p q => ?_⟩
  have h := r (some p) (some q)
  rwa [on_chart a,on_chart a,kernel,kernel,u p,u q] at h

theorem force (h : ∀ (f : Perm X) (d : K), d ≠ 0 →
    (∀ p, B.norm (f p) = d * B.norm p) → (∀ p q, B.gap (f p) (f q) = d * B.gap p q) →
    ∃ t, ∀ p, f p = C.stretch t p) : C.Pair := by
  intro g
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨d,n,r⟩ := B.similarity g.property a
    have k := Option.some.inj ((on_chart a 0).symm.trans b)
    have y (p : X) : B.norm (g.val.removeNone p) = d * B.norm p := by
      simpa only [k,B.right] using r p 0
    obtain ⟨t,u⟩ := h _ _ n y r
    refine ⟨t,Subtype.ext (Equiv.ext ?_)⟩
    rintro (_|p)
    · exact a.symm
    rw [on_chart a,u]
    rfl
  rintro ⟨t,rfl⟩
  exact ⟨rfl,by simp [C.stretch_zero]⟩

end Pairing

end Ovoid

end QIso.Supplement
