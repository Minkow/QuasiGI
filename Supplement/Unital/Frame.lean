import Supplement.RankOne.Line
import Supplement.SplitFour.Flags
import Supplement.FiveDegree.Width

/-!
# A hyperbolic pair in a unitary three-space

All nonzero scales occur on the first endpoint. In particular,
the exchange can send the first vector to the second exactly.
This gives transitivity on the nonzero singular vectors.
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

structure Frame (O : Model K V) where
  dim : finrank K V = 3
  twist : Twisted O.s
  chart : Chart O 1
  tail : PolarPair.Anisotropic chart

theorem choose [Finite K] [Finite V] (dim : finrank K V = 3) (t : Twisted O.s) :
    Nonempty (Frame O) := by
  obtain ⟨n,C,h,v⟩ := maximal_chart O
  have k := C.rank
  have q : n = 1 := by omega
  subst n
  exact ⟨⟨dim,t,C,v⟩⟩

namespace Frame

variable (A : Frame O)
abbrev pair := planePair A.chart 0

theorem rest [Finite V] : finrank K A.pair.part.rest = 1 := by
  have := A.pair.rank
  have := A.dim
  omega

variable [Finite K] [Finite V]

include A in
theorem parameters : RankOne.ParametersAt O :=
  RankOne.twisted_parameters A.pair A.dim A.twist

theorem full : FullAt (Recognition.Derived O) O A.pair.u := by
  obtain ⟨n,s,l,f⟩ := RankOne.pivot_full A.pair A.parameters
  refine ⟨n,s,?_,?_⟩
  · intro t m
    obtain ⟨g,h,w⟩ := l t m
    exact ⟨g,h.1,w⟩
  intro w m
  refine ⟨m,fun t => ?_⟩
  obtain ⟨g,k,u⟩ := (f w m).2 t
  exact ⟨g,k.1,u⟩

theorem scale (a : K) (n : a ≠ 0) :
    ∃ g ∈ Recognition.Derived O, g A.pair.u = a • A.pair.u := by
  obtain ⟨g,h⟩ := RankOne.all_scales A.chart A.dim A.tail A.twist n
  exact ⟨g,h.mem,h.left⟩

theorem exchange :
    ∃ g ∈ Recognition.Derived O, g A.pair.u = A.pair.v := by
  have p : 0 < finrank K A.chart.W := by have := A.chart.rank; have := A.dim; omega
  obtain ⟨g,d,h,n,k,_⟩ := RankOne.exchange_point A.chart p A.tail A.parameters
  obtain ⟨f,m,u⟩ := A.scale d⁻¹ (inv_ne_zero n)
  exact ⟨g*f,mul_mem h m,by rw [LinearEquiv.mul_apply,u,map_smul,k,inv_smul_smul₀ n]⟩

theorem acts {y : V} (s : Singular O y) (n : y ≠ 0) :
    ∃ g ∈ Recognition.Derived O, g A.pair.u = y := by
  obtain ⟨g,m,h⟩ := A.exchange
  exact SplitFour.transitive A.pair (Recognition.inside O) A.full m h A.scale s n

end Frame

end QIso.Supplement.Unital
