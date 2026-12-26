import Supplement.RankOne.Long
import Supplement.RankOne.Determinant
import Supplement.PolarPair.Point
import Supplement.FullDegree.Scalar

/-!
# Exchanging a hyperbolic pair through a third singular point

The allowed scale at the first endpoint is determined by the
pairing of the third vector with that endpoint. All three moves
can be made in the derived group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankOne
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]
open LowPolar SmallRank Recognition Trim Hyperbolic
variable {H : Subgroup (V ≃ₗ[K] V)} {P : Pair O}
  {w : V} {a d : K}

variable {g h : V ≃ₗ[K] V} {x y z : V} {b c : K}
  [Finite K] [Finite V]

def ParametersAt (O : Model K V) : Prop :=
  FixedPair.Enough O.s ∨
    (3 ≤ finrank K V ∧ 2 < Nat.card K ∧ (¬ FullDegree.Flat O ∨ (2 : K) ≠ 0))

omit [Finite V] in
theorem ParametersAt.size (r : ParametersAt O) : 2 < Nat.card K := by
  rcases r with s | ⟨_,q,_⟩
  · have k := (fixedUnits O.s).card_le_card_group
    rw [Nat.card_units] at k
    unfold FixedPair.Enough at s
    omega
  exact q

theorem ParametersAt.long (r : ParametersAt O) (P : Pair O) (t : K)
    (m : PolarPair.Admits O t) : HasLong (Recognition.Derived O) O P.u t := by
  rcases r with s | ⟨d,q,h⟩
  · exact long_at P s m
  obtain ⟨g,j,u⟩ := FullDegree.central_small P d q h m
  exact ⟨_,⁅g,j⁆.val.property,u⟩

theorem pivot_full (P : Pair O) (r : ParametersAt O) :
    FullAt (point P) O P.u := by
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  refine ⟨(pair_nz P).1,s,?_,?_⟩
  · intro t m
    obtain ⟨f,i,u⟩ := r.long P t m
    exact ⟨_,⟨i,by rw [u,P.uu,mul_zero,zero_smul,add_zero]⟩,u⟩
  intro w p
  let U := growth (point P) s
  let v := w - O.B P.v w • P.u
  have q : O.B P.u v = 0 := by
    rw [show v = _ from rfl,O.B.sub_right,p,O.B.scale,P.uu,mul_zero,sub_zero]
  have k : O.B P.v v = 0 := by
    rw [show v = _ from rfl,O.B.sub_right,O.B.scale,P.vu,mul_one,sub_self]
  have t : v ∈ U := by
    refine ⟨q,fun a => ?_⟩
    have b : O.B P.u (a • v) = 0 := by rw [O.B.scale,q,mul_zero]
    obtain ⟨g,m,d,h⟩ := SmallRank.over_two P r.size b
      (by rw [O.B.scale,k,mul_zero])
    exact ⟨_,⟨m,h.fixes P.uu (O.B.flip_zero b)⟩,d,h⟩
  have a := U.add_mem t (U.smul_mem (O.B P.v w) (own _ _))
  rwa [show v = _ from rfl,sub_add_cancel] at a

theorem pivot_move (P : Pair O) (r : ParametersAt O)
    (m : Singular O y) (n : Singular O z)
    (p : O.B P.u y ≠ 0) (q : O.B P.u z = O.B P.u y) :
    ∃ g ∈ Recognition.Derived O, g P.u = P.u ∧ g y = z := by
  obtain ⟨g,b,t⟩ := (pivot_full P r).move (fun _ h => Recognition.inside O h.1) m n p q
  exact ⟨g,b.1,b.2,t⟩

def Flips (P : Pair O) (g : V ≃ₗ[K] V) (a : K) :=
  g ∈ Recognition.Derived O ∧ a ≠ 0 ∧ g P.u = a • P.v ∧
    ∃ b : K, b ≠ 0 ∧ g P.v = b • P.u

theorem turn (P : Pair O) (r : ParametersAt O)
    (s : Singular O z) (p : O.B P.v z = 1) (q : O.B P.u z = a * -O.s.η) (n : a ≠ 0) :
    ∃ g, Flips P g a := by
  have l : Singular O P.u := ⟨P.uu,P.qu⟩
  have j : Singular O P.v := ⟨P.vv,P.qv⟩
  obtain ⟨f,u,x,y⟩ := pivot_move (reverse P) r l s
    (by change O.B P.v P.u ≠ 0; rw [P.vu]; exact one_ne_zero) (p.trans P.vu.symm)
  obtain ⟨g,m,k,t⟩ := pivot_move P r s (j.scale a)
    (by rw [q]; exact mul_ne_zero n (neg_ne_zero.mpr (eta_ne O)))
    (by rw [O.B.scale,P.uv,q])
  have e : O.B P.v (g P.v) ≠ 0 := by
    intro b
    have c := ((Recognition.inside O m).1 z P.v).symm
    rw [t,O.B.scale_left,b,mul_zero] at c
    exact one_ne_zero (p.symm.trans (O.B.flip_zero c))
  obtain ⟨h,w,d,o⟩ := pivot_move (reverse P) r (j.image (Recognition.inside O m))
    (l.scale (O.B P.v (g P.v))) e (by
      change O.B P.v _ = O.B P.v _
      rw [O.B.scale,P.vu,mul_one])
  change f P.v = P.v at x
  change h P.v = P.v at d
  refine ⟨h*(g*f),mul_mem w (mul_mem m u),n,?_,_,e,?_⟩
  · rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,y,t,map_smul,d]
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,x,o]

end QIso.Supplement.RankOne
