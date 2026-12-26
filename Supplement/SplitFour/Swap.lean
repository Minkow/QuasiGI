import Supplement.FixedPair.Second
import Supplement.RankOne.Plane

/-!
# Interchanging the two blocks of a split four-space

The absence of long roots forces the orthogonal case. The
exchange is made on just the second hyperbolic pair.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SplitFour
open Module Submodule Subgroup Isometry PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
open Recognition Trim LowPolar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {H : Subgroup (V ≃ₗ[K] V)}
  {x y z : V} {g : V ≃ₗ[K] V} {T : Type v} [Group T]

variable (C : Chart O 2)
open FixedPair

theorem shape (P : Pair O) (z : NoLong O) :
    (∀ c, O.s.σ c = c) ∧ (∃ x, O.N x ≠ 0) ∧ O.s.η = -1 := by
  have b : ¬ SplitCase O := by
    intro w
    obtain ⟨a,n,h⟩ := RankOne.direction P w
    exact n (z _ h)
  unfold SplitCase Hyperbolic.Twisted at b
  push_neg at b
  obtain ⟨x,h⟩ := b.2
  have a := O.eigen x
  rw [b.1] at a
  exact ⟨b.1,⟨x,h⟩,neg_eq_iff_eq_neg.mp (mul_right_cancel₀ h (a.trans (one_mul _).symm))⟩

def exchangeAt := extend (planePair C 1) (exchange O)

theorem isometry : exchangeAt C ∈ fullGroup O := swap_mem _

theorem away (x : V) (a : O.B (E C 1) x = 0) (b : O.B (F C 1) x = 0) :
    exchangeAt C x = x := by
  let P := planePair C 1
  have m : x ∈ P.part.rest := by
    apply (P.part.orth _).mpr
    intro y
    change O.B (y.1 • E C 1 + y.2 • F C 1) x = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,a,b,mul_zero,mul_zero,zero_add]
  have h := evaluate P (exchange O) 0 ⟨x,m⟩
  simp only [map_zero,Sesqui.Part.apply,zero_add] at h
  exact h

theorem fix_first : exchangeAt C (E C 0) = E C 0 :=
  away C _ (EE _ _ _) (by rw [FE,if_neg (by decide)])

theorem fix_second : exchangeAt C (F C 0) = F C 0 :=
  away C _ (by rw [EF,if_neg (by decide)]) (FF _ _ _)

theorem convert (a b : K) :
    exchangeAt C (a • E C 1 + b • F C 1) = (-O.s.η*b) • E C 1 + a • F C 1 := by
  let P := planePair C 1
  have h := evaluate P (exchange O) (a,b) 0
  rw [exchange_apply,P.part.apply,P.part.apply,Submodule.coe_zero,add_zero,add_zero] at h
  exact h

theorem flip_first : exchangeAt C (E C 1) = F C 1 := by
  simpa only [one_smul,zero_smul,mul_zero,zero_add,add_zero] using convert C 1 0

theorem flip_second (z : NoLong O) : exchangeAt C (F C 1) = E C 1 := by
  simpa only [one_smul,zero_smul,mul_one,zero_add,add_zero,(shape (planePair C 0) z).2.2,neg_neg]
    using convert C 0 1

end QIso.Supplement.SplitFour
