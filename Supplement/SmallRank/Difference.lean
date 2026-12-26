import Supplement.SmallRank.Translation
import Supplement.PolarPair.Residual
import Supplement.SmallRank.Shear

/-!
# Translations in the derived group

Conjugate by a nontrivial fixed-field diagonal. Right division
retains the difference of the two vector parameters, even when
their pairing is nonzero.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Isometry PolarPair
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open Recognition LowPolar
variable {x u w : V} {a b : K} {g h : V ≃ₗ[K] V}

theorem divide [Finite V] (s : Singular O x) (p : O.B x w = 0) (q : O.B x u = 0)
    (l : Slide O x (w+u) a g) (r : Slide O x u b h) :
    ∃ d, Slide O x w d (g*h⁻¹) := by
  obtain ⟨t,_,e,y⟩ := translation s p
  have m := l.difference (y.mul r s p q) s (by rw [O.B.add,p,q,zero_add])
  have k := m.slide.mul y s (O.B.zero_right _) p
  rw [zero_add,mul_inv_rev,←mul_assoc,inv_mul_cancel_right] at k
  exact ⟨_,k⟩

theorem slide [Finite V] [Finite K] (P : Pair O) (large : 1 < Nat.card (fixedUnits O.s))
    (p : O.B P.u w = 0) (q : O.B P.v w = 0) :
    HasSlide (Recognition.Derived O) O P.u w := by
  obtain ⟨a,f,n⟩ := nontrivial_fixed (O := O) large
  let c := ((a : K) - 1)⁻¹
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  have u : O.B P.u (c • w) = 0 := by rw [O.B.scale,p,mul_zero]
  have v : O.B P.v (c • w) = 0 := by rw [O.B.scale,q,mul_zero]
  obtain ⟨g,k,t,b⟩ := translation s u
  have j := preserve P a f
  have r := b.conj j
  rw [LowPolar.first,axis_perp P a _ u v] at r
  have l := r.scale
  have z : (a : K) * c = 1+c := by
    have d := mul_inv_cancel₀ (sub_ne_zero.mpr n)
    rw [sub_mul,one_mul] at d
    exact sub_eq_iff_eq_add.mp d
  rw [f,smul_smul,z,add_smul,one_smul] at l
  exact ⟨_,Subgroup.commutator_mem_commutator j k,divide s p u l b⟩

def reverse (P : Pair O) : Pair O where
  u := P.v
  v := (-O.s.η) • P.u
  uu := P.vv
  vv := (Singular.scale (show Singular O P.u from ⟨P.uu,P.qu⟩) _).1
  vu := by rw [O.B.scale_left,O.B.swap P.v P.u,P.vu,map_one,mul_one,O.sign,O.twist,
    map_neg,neg_mul_neg,cancel]
  qu := P.qv
  qv := (Singular.scale (show Singular O P.u from ⟨P.uu,P.qu⟩) _).2

theorem long [Finite V] [Finite K] (P : Pair O) (large : 1 < Nat.card (fixedUnits O.s))
    (s : Singular O w) (p : O.B P.u w = 0) (q : O.B P.v w = 0)
    (m : PolarPair.Admits O a) : HasLong (Recognition.Derived O) O w a := by
  have y : Singular O P.u := ⟨P.uu,P.qu⟩
  have z : Singular O P.v := ⟨P.vv,P.qv⟩
  obtain ⟨g,i,r⟩ := m.realize y
  obtain ⟨f,t⟩ := Recognition.root z s q
  obtain ⟨c,b,d⟩ := nontrivial_fixed (O := O) large
  apply extract_long r y s p m f.property _ _ (Subgroup.commutator_mem_commutator f.property i)
  · rw [t,step,P.vu,one_smul,O.B.flip_zero p,mul_zero,zero_smul,add_zero]
  exact short P b d (s.scale _) (by rw [O.B.scale,p,mul_zero]) (by rw [O.B.scale,q,mul_zero])

theorem at_pair [Finite V] [Finite K] (P : Pair O)
    (room : 7 ≤ finrank K V ∨ 1 < Nat.card (fixedUnits O.s))
    (p : O.B P.u w = 0) (q : O.B P.v w = 0) :
    HasSlide (Recognition.Derived O) O P.u w := by
  rcases room with h|h
  · exact residual_slide (by omega) ⟨P.uu,P.qu⟩ p
  exact slide P h p q

theorem at_pair_short [Finite V] [Finite K] (P : Pair O)
    (room : 7 ≤ finrank K V ∨ 1 < Nat.card (fixedUnits O.s))
    (s : Singular O w) (p : O.B P.u w = 0) (q : O.B P.v w = 0) :
    HasShort (Recognition.Derived O) O P.u w := by
  rcases room with h|h
  · exact short_derived (by omega) ⟨P.uu,P.qu⟩ s p
  obtain ⟨c,b,d⟩ := nontrivial_fixed (O := O) h
  exact short P b d s p q

end QIso.Supplement.SmallRank
