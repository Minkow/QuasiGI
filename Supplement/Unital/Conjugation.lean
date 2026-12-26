import Supplement.Unital.Diagonal
import Supplement.Unital.Commutator

/-!
# The two weights on the translation group

For first weight a, conjugation multiplies the long parameter by
the norm of a. On the residual line it multiplies by the product
of the conjugate of a and the third diagonal weight.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Module Submodule Subgroup Isometry PolarPair SmallRank
open Polar hiding step
open Recognition Trim LowPolar Hyperbolic FullDegree
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {T : Type v} [Group T]

namespace Frame
variable (A : Frame O) [Finite K] [Finite V]

open SmallDegree
local notation "P₀" => A.pair
local notation "R" => A.pair.part.rest
local notation "U" => FullDegree.group A.pair
local notation "D" => Recognition.Derived O
local notation "Z₀" => MonoidHom.ker (projection A.pair)

variable {g : Recognition.Derived O} {a : K}

def rescale (w : RankOne.Weights P₀ g.val a) : U →* U :=
  { toFun := fun u => ⟨g*u.val*g⁻¹,
      (Subgroup.mem_normalizer_iff.mp (A.normalizes w.left) _).mp u.property⟩
    map_one' := Subtype.ext (map_one (MulAut.conj g))
    map_mul' u v := Subtype.ext (map_mul (MulAut.conj g) u.val v.val) }

theorem rescale_long (w : RankOne.Weights P₀ g.val a) {u : U} {t : K}
    (l : Long O A.pair.u t u.val.val) :
    Long O A.pair.u (t*(a*O.s.σ a)) (A.rescale w u).val.val := by
  have h := l.conj (Recognition.inside O g.property)
  rw [w.left] at h
  rw [←mul_assoc]
  exact h.scale

theorem norm_fixes (w : RankOne.Weights P₀ g.val a) (k : a * O.s.σ a = 1)
    (u : U) (v : u ∈ Z₀) : A.rescale w u = u := by
  obtain ⟨t,l⟩ := (A.long_iff u).mp v
  have h := A.rescale_long w l
  rw [k,mul_one] at h
  exact Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => (h x).trans (l x).symm))

theorem weights (n : a ≠ 0) :
    ∃ g : D, ∃ w : RankOne.Weights P₀ g.val a, ∃ c : K,
      1 = a * (O.s.σ a)⁻¹ * c ∧
      ∀ u : U, param P₀ (A.rescale w u) = (O.s.σ a * c) • param P₀ u := by
  obtain ⟨f,w⟩ := RankOne.all_scales A.chart A.dim A.tail A.twist n
  obtain ⟨c,k,t⟩ := RankOne.third P₀ A.dim w.mem w.left w.right
  refine ⟨⟨f,w.mem⟩,w,c,k,fun u => ?_⟩
  obtain ⟨d,l⟩ := spec P₀ u
  have j := l.conj (Recognition.inside O w.mem)
  rw [w.left,t] at j
  apply SmallDegree.unique P₀ (spec P₀ _)
  refine ⟨d*a*O.s.σ a,?_⟩
  have b := j.scale
  rw [smul_smul] at b
  exact b

theorem cube_weight (r : 3 ≤ width O) :
    ∃ g : D, ∃ a : K, ∃ w : RankOne.Weights P₀ g.val a, ∃ b : K,
      O.s.σ b ≠ b ∧ ∀ u : U, param P₀ (A.rescale w u) = b • param P₀ u := by
  obtain ⟨a,h⟩ := FixedPair.cube A.twist (A.units r)
  have n : a ≠ 0 := fun z => h (by rw [z,map_pow,map_zero])
  obtain ⟨g,w,c,k,s⟩ := A.weights n
  exact ⟨g,a,w,_,RankOne.independent n h k,s⟩

theorem norm_one (r : 3 ≤ width O) :
    ∃ g : D, ∃ a : K, ∃ w : RankOne.Weights P₀ g.val a, ∃ b : K,
      a * O.s.σ a = 1 ∧ b ≠ 1 ∧
      ∀ u : U, param P₀ (A.rescale w u) = b • param P₀ u := by
  obtain ⟨x,h⟩ := FixedPair.cube A.twist (A.units r)
  have n : x ≠ 0 := fun z => h (by rw [z,map_pow,map_zero])
  have j := (map_ne_zero O.s.σ).mpr n
  let d := x / O.s.σ x
  have v := div_ne_zero n j
  have m : O.s.σ d = d⁻¹ := by rw [show d = _ from rfl,map_div₀,O.s.invol,inv_div]
  obtain ⟨f,t,c,k,s⟩ := A.weights v
  refine ⟨f,d,t,_,by rw [m,mul_inv_cancel₀ v],?_,s⟩
  intro b
  change O.s.σ d * c = 1 at b
  rw [m] at b
  have l : c = d := mul_left_cancel₀ (inv_ne_zero v) (b.trans (inv_mul_cancel₀ v).symm)
  have y : d^3 = 1 := by
    change 1 = d * (O.s.σ d)⁻¹ * c at k
    rw [m,inv_inv,l] at k
    rw [pow_succ,sq,k.symm]
  rw [show d = _ from rfl,div_pow,div_eq_one_iff_eq (pow_ne_zero _ j)] at y
  exact h (by rw [map_pow,y])

end Frame
end QIso.Supplement.Unital
