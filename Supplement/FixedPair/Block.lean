import Supplement.FixedPair.Cycle

/-!
# The cycle and its first shear

Choose the coefficient of the shear before adjoining the
translation on the other positions. The conclusion holds for
any subgroup containing the signed cycle and one line of shears.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
variable {N : Type} [Fintype N] [DecidableEq N] {i j k : N}
  {H : Subgroup (SpecialLinearGroup N K)} {g : SpecialLinearGroup N K}

def Starter (s : Shape K) (i : N) :=
  ∃ (σ : Equiv.Perm N) (g : SpecialLinearGroup N K) (f : N → Kˣ) (e : i ≠ σ i) (a : K),
    SL.Signed g σ f ∧ ∀ H : Subgroup (SpecialLinearGroup N K),
      g ∈ H → Ray s H e a → H = ⊤

theorem two [Finite K] (r : Enough s) : Starter s (0 : Fin 2) := by
  have ij : (0 : Fin 2) ≠ 1 := by decide
  let g := move K ij 1 * move K ij.symm (-1) * move K ij 1
  have sw : Equiv.swap (0 : Fin 2) 1 = finRotate 2 := by
    ext i
    have u : i = 0 ∨ i = 1 := by omega
    rcases u with rfl|rfl
    · rw [Equiv.swap_apply_left]; rfl
    rw [Equiv.swap_apply_right]; rfl
  have t := SL.exchange (K := K) ij
  rw [sw] at t
  have b : ∃ a : K, a ≠ 0 ∧ (Twisted s → s.σ (a^2) ≠ a^2) := by
    by_cases h : Twisted s
    · obtain ⟨a,u⟩ := square h
      exact ⟨a,fun e => u (by rw [e,sq,zero_mul,map_zero]),fun _ => u⟩
    exact ⟨1,one_ne_zero,fun u => (h u).elim⟩
  obtain ⟨a,n,p⟩ := b
  refine ⟨_,g,_,ij,a,t,fun H m u => ?_⟩
  have d : ∀ i, i ≠ finRotate 2 i := by
    intro i
    exact ((PolarPair.cyclic (by decide : 2 ≤ 2)).apply_ne
      ⟨0,Finset.mem_univ _,1,Finset.mem_univ _,ij⟩ (Finset.mem_univ i)).symm
  apply SL.finish (PolarPair.cyclic (by decide)) d t m 0
  by_cases h : Twisted s
  · have q := u.go t m
    have v : Ray s H ij.symm (-a) := by
      simpa [Steinberg.signs,show finRotate 2 0 = 1 from rfl,show finRotate 2 1 = 0 from rfl]
        using q
    have k := v.negative
    rw [neg_neg] at k
    exact u.both r k (p h)
  exact u.ordinary n h

theorem three [Finite K] (r : Enough s) : Starter s (0 : Fin 3) := by
  obtain ⟨g,f,t⟩ := SL.signed K (finRotate 3)
  let b := (f 0 : K)
  let c := (f 1 : K)
  let d := (f 2 : K)
  obtain ⟨a,n,m⟩ := weighted r (b^2/(c*d))
    (div_ne_zero (pow_ne_zero _ (f 0).ne_zero) (mul_ne_zero (f 1).ne_zero (f 2).ne_zero))
  have ij : (0 : Fin 3) ≠ 1 := by decide
  have jk : (1 : Fin 3) ≠ 2 := by decide
  have ki : (2 : Fin 3) ≠ 0 := by decide
  refine ⟨finRotate 3,g,f,ij,a,t,fun H p u => ?_⟩
  apply SL.finish (PolarPair.cyclic (by decide)) (PolarPair.away (by decide)) t p 0
  by_cases h : Twisted s
  · have v : Ray s H jk (b*a/c) := u.go t p
    have w : Ray s H ki (c*(b*a/c)/d) := v.go t p
    refine u.triangle ki v w n ?_
    have nz : c ≠ 0 := (f 1).ne_zero
    rw [show a * (b*a/c) * (c*(b*a/c)/d) = b^2/(c*d) * a^3 by
      have : d ≠ 0 := (f 2).ne_zero
      field_simp]
    exact m h
  exact u.ordinary n h

end QIso.Supplement.FixedPair
