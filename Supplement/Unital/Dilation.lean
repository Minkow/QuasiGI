import Supplement.Unital.Conjugation
import Supplement.Unital.Support

/-!
# Scalar dilations on the long translations

Every nonzero fixed scalar is a norm. Pullback along these conjugations
therefore gives distinct characters from one nontrivial character.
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
local notation "F" => fixedUnits O.s

def Acts (f : Z₀ →* Z₀) (x : K) :=
  ∀ (z : Z₀) (t : K), Long O A.pair.u t z.val.val.val →
    Long O A.pair.u (t*x) (f z).val.val.val

theorem dilations (x : F) :
    ∃ (g : D) (f : Z₀ →* Z₀), (∀ z : Z₀, (f z).val.val = g*z.val.val*g⁻¹) ∧
      A.Acts f x.val.val := by
  obtain ⟨a,n,k⟩ := norm_onto A.twist x.val.ne_zero ((divU_iff _ _).mp x.property)
  obtain ⟨g,w,_⟩ := A.weights n
  have h (z : Z₀) : A.rescale w z.val ∈ Z₀ := by
    obtain ⟨t,l⟩ := (A.long_iff z.val).mp z.property
    exact (A.long_iff _).mpr ⟨_,A.rescale_long w l⟩
  let f : Z₀ →* Z₀ := {
    toFun z := ⟨_,h z⟩
    map_one' := Subtype.ext (map_one (A.rescale w))
    map_mul' z y := Subtype.ext (map_mul (A.rescale w) z.val y.val) }
  refine ⟨g,f,fun z => rfl,fun z t l => ?_⟩
  rw [←k]
  exact A.rescale_long w l

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000

variable {Z : Type v} [CommGroup Z]

theorem distinct {χ : Z₀ →* Z} {x y : F} {f g : Z₀ →* Z₀} (h : A.Acts f x.val.val) (k : A.Acts g y.val.val)
    (n : χ ≠ 1) (m : χ.comp f = χ.comp g) : x = y := by
  by_contra b
  have j : x.val.val - y.val.val ≠ 0 := sub_ne_zero.mpr
    (fun e => b (Subtype.ext (Units.ext e)))
  have v : O.s.σ (x.val.val - y.val.val)⁻¹ = (x.val.val - y.val.val)⁻¹ := by
    rw [map_inv₀,map_sub,(divU_iff _ _).mp x.property,(divU_iff _ _).mp y.property]
  apply n
  apply MonoidHom.ext
  intro z
  obtain ⟨t,l⟩ := (A.long_iff z.val).mp z.property
  have u := l.admits (singular_u P₀) (nz_u P₀) (Recognition.inside O z.val.val.property)
  obtain ⟨a,r⟩ := A.long_exists (RankOne.times u v)
  let d : Z₀ := ⟨a,(A.long_iff a).mpr ⟨_,r⟩⟩
  have q := (h d _ r).slide.difference (k d _ r).slide (singular_u P₀) (O.B.zero_right _)
  rw [←mul_sub,mul_assoc,inv_mul_cancel₀ j,mul_one] at q
  have e : f d * (g d)⁻¹ = z := Subtype.ext (Subtype.ext (Subtype.ext
    (LinearEquiv.ext fun u => (q u).trans (l u).symm)))
  have a' : χ (f d) = χ (g d) := DFunLike.congr_fun m d
  change χ z = 1
  rw [←e,map_mul,map_inv,a',mul_inv_cancel]

end Frame
end QIso.Supplement.Unital
