import Supplement.Unital.Conjugation

/-!
# Lifting an automorphism to the translation group

An automorphism stabilizing the pair and fixing the diagonal pointwise
induces an endomorphism of the translation group. The lift commutes
with every diagonal conjugation.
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

variable (e : T ≃* Projectivization (fullGroup O)) (p : ℕ) [Fact p.Prime] [CharP K p]
local notation "X" => A.sylow e p
local notation "Y" => A.opposite e p
local notation "Z₀" => MonoidHom.ker (projection A.pair)
local notation "C₀" => fixers (A.sylow e p) (A.opposite e p)

def restriction (b : C₀) : U →* A.root e where
  toFun u := ⟨b.val.val (A.embed e u),Unital.image b.val
    (show A.embed e u ∈ (A.sylow e p).toSubgroup from ⟨_,u.property,rfl⟩)⟩
  map_one' := by
    apply Subtype.ext
    change b.val.val (A.embed e 1) = 1
    rw [map_one,map_one]
  map_mul' := by
    intro x y
    apply Subtype.ext
    change b.val.val (A.embed e (x*y)) = b.val.val (A.embed e x) * b.val.val (A.embed e y)
    rw [map_mul,map_mul]

def lift (b : C₀) : U →* U :=
  (A.rootEquiv e).symm.toMonoidHom.comp (A.restriction e p b)

theorem lift_spec (b : C₀) (u : U) :
    A.embed e (A.lift e p b u) = b.val.val (A.embed e u) :=
  congrArg (fun z : A.root e => z.val) ((A.rootEquiv e).apply_symm_apply (A.restriction e p b u))

theorem lift_mul (a b : C₀) (u : U) :
    A.lift e p (a*b) u = A.lift e p a (A.lift e p b u) := by
  apply A.injective e
  rw [A.lift_spec,A.lift_spec,A.lift_spec]
  rfl

theorem commutes (b : C₀) {g : D} {a : K} (w : RankOne.Weights P₀ g.val a) (u : U) :
    A.lift e p b (A.rescale w u) = A.rescale w (A.lift e p b u) := by
  have k (v : U) : A.embed e (A.rescale w v) = π e g * A.embed e v * (π e g)⁻¹ := by
    change π e (g*v.val*g⁻¹) = _
    rw [map_mul,map_mul,map_inv]
    rfl
  apply A.injective e
  rw [A.lift_spec,k,k,A.lift_spec,map_mul,map_mul,map_inv,b.property _ (A.diagonal_mem e p w)]

theorem respects (b : C₀) {g h : U} (m : param P₀ g = param P₀ h) :
    param P₀ (A.lift e p b g) = param P₀ (A.lift e p b h) := by
  have k : g*h⁻¹ ∈ Z₀ := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
    exact congrArg Multiplicative.ofAdd m
  obtain ⟨x,y,r⟩ := A.commutators _ k
  have v := A.comm_mem (A.lift e p b x) (A.lift e p b y)
  rw [←map_commutatorElement,r,MonoidHom.mem_ker] at v
  change ((projection P₀).comp (A.lift e p b)) (g*h⁻¹) = 1 at v
  rw [map_mul,map_inv,mul_inv_eq_one] at v
  exact Multiplicative.ofAdd.injective v

end Frame
end QIso.Supplement.Unital
