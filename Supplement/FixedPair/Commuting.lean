import Supplement.SmallRank.Split
import Supplement.FullDegree.Scalar
import Supplement.FixedPair.Combine

/-!
# Commuting roots on a split orthogonal four-space

When no nonzero long translation is permitted, two short roots
at one singular point commute. Every mixed root on two planes
shares such a point with either a positive or a negative root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open Isometry LowPolar PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {n : ℕ} {C : Chart O n} {i j : Fin n} {t : Kˣ}
  {H : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V}
open Module Recognition Trim Subgroup
variable {c b d : K} {u v w : V} {f : V ≃ₗ[K] V}
  {T : Type v} [Group T]

theorem endpoint [Finite K] (C : Chart O 2) (dim : finrank K V = 4)
    (l : ContainsLinear C H)
    (y : E C 1 ∈ growth H (singE C 0))
    (u : ∃ t, Seed O t ∧ HasLong H O (E C 1) t) : FullAt H O (E C 0) := by
  obtain ⟨t,s,k⟩ := u
  obtain ⟨h,r,v,e⟩ := l.send_E 1 0
  have a := k.conj r v
  rw [e] at a
  have d : finrank K C.W = 0 := by have := C.rank; omega
  refine ⟨nzE _ _,singE _ _,seed_all s (singE _ _) (l.scale_E le_rfl 0) a,?_⟩
  apply perpendicular C
  · intro i
    by_cases b : i = 0
    · subst i
      exact own _ _
    rw [show i = 1 by omega]
    exact y
  · intro i b
    exact (l.positive b).grows _ (by rw [EF,if_neg b])
  intro w
  haveI : Subsingleton C.W := finrank_zero_iff.mp d
  rw [Subsingleton.elim w 0,map_zero]
  exact Submodule.zero_mem _

theorem solid [Finite K] (C : Chart O 2) (dim : finrank K V = 4)
    (sub : H ≤ fullGroup O) (l : ContainsLinear C H)
    (y : E C 1 ∈ growth H (singE C 0))
    (u : ∃ t, Seed O t ∧ HasLong H O (E C 1) t)
    (m : g ∈ H) (z : O.B (E C 1) (g (E C 1)) ≠ 0) : Ready H O := by
  have f := endpoint C dim l y u
  obtain ⟨h,r,v,e⟩ := l.send_E 0 1
  have b := f.conj r (sub r)
  rw [e] at b
  exact ⟨_,b,g,m,z⟩

def NoLong (O : Model K V) : Prop := ∀ a, PolarPair.Admits O a → a = 0

theorem at_point (z : NoLong O) (s : Singular O u) (n : u ≠ 0)
    (p : O.B u v = 0) (q : O.B u w = 0) (a : PolarPair.Short O u v g)
    (b : PolarPair.Short O u w f) (x : g ∈ fullGroup O) (y : f ∈ fullGroup O) :
    g*f = f*g := by
  have d := FullDegree.scalar_formula s p q a.slide b.slide rfl rfl
  have m := commutator_mem_commutator x y
  have e := z _ (d.admits s n (Recognition.inside O m))
  rw [e] at d
  exact commutatorElement_eq_one_iff_mul_comm.mp
    ((show HasLong ⊥ O u 0 from ⟨1,one_mem _,zero_long _ _⟩).mem d)

theorem either_point {x : V} {r : Fin n → V} {i j k : Fin n}
    (z : NoLong O) (s : Singular O (r k)) (n : r k ≠ 0)
    (p : O.B (r k) x = 0) (q : ∀ i, O.B (r k) (r i) = 0)
    (a : PolarPair.Short O (r k) x g)
    (ij : i = k ∨ j = k) (b : PolarPair.Short O (r i) (c • r j) f)
    (u : g ∈ fullGroup O) (v : f ∈ fullGroup O) : g*f = f*g := by
  by_cases e : i = k
  · subst i
    exact at_point z s n p (by rw [O.B.scale,q,mul_zero]) a b u v
  have e : j = k := ij.resolve_left e
  subst j
  exact at_point z s n p (by rw [O.B.scale,O.B.scale,q,mul_zero,mul_zero]) a b.swap.scale u v

theorem commutes (C : Chart O 2) (z : NoLong O) {i j : Fin 2} (ij : i ≠ j)
    (b : PolarPair.Short O (E C i) (c • E C j) f ∨
      PolarPair.Short O (F C i) (c • F C j) f)
    (v : f ∈ fullGroup O) (A : SpecialLinearGroup (Fin 2) K) :
    linear C A * f = f * linear C A := by
  have h : (centralizer {f}).comap (linear C) = ⊤ := by
    apply BlockTest.generated
    intro k l t a
    apply mem_centralizer_singleton_iff.mpr
    have u := elementary_step C t a
    rcases b with b|b
    · apply either_point z (singE C k) (nzE C k) _ (EE C k) u.swap.scale (by omega : i = k ∨ j = k) b (linear_iso _ _) v
      rw [O.B.scale,O.B.scale,EF,if_neg t,mul_zero,mul_zero]
    apply either_point z (singF C l) (nzF C l) _ (FF C l) u (by omega : i = l ∨ j = l) b (linear_iso _ _) v
    rw [O.B.scale,FE,if_neg t.symm,mul_zero]
  exact mem_centralizer_singleton_iff.mp ((show A ∈ (centralizer {f}).comap (linear C) by
    rw [h]; trivial))

end QIso.Supplement.FixedPair
