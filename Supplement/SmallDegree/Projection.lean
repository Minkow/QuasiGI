import Supplement.FullDegree.Orbit
import Supplement.Recognition.Width

/-!
# The projection of a translation subgroup

The effect on vectors orthogonal to the pair recovers the vector
parameter. The scalar kernel embeds in the admissible coefficients.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V]

omit [Finite V] in
theorem unique {g : Derived O} {z w : R} (a : Param P g z) (b : Param P g w) : z = w := by
  obtain ⟨t,f⟩ := a
  obtain ⟨d,h⟩ := b
  apply sub_eq_zero.mp
  apply P.residual.B.reg
  intro v
  have m := add_left_cancel ((f.perp (left P v)).symm.trans (h.perp (left P v)))
  have e := mul_left_cancel₀ ((map_ne_zero O.s.σ).mpr (eta_ne _))
    (smul_left_injective K (nz_u P) m)
  rw [P.residual.B.sub_left,sub_eq_zero]
  exact e

def param (g : group P) : R := (data P g).choose

theorem spec (g : group P) : Param P g.val (param P g) := (data P g).choose_spec

theorem param_zero : param P 1 = 0 :=
  unique P (spec P 1) ⟨0,(zero_long O P.u).slide⟩

theorem param_add (g h : group P) : param P (g*h) = param P g + param P h :=
  unique P (spec P _) (product P (spec P g) (spec P h))

def projection : group P →* Multiplicative R where
  toFun g := Multiplicative.ofAdd (param P g)
  map_one' := congrArg Multiplicative.ofAdd (param_zero P)
  map_mul' g h := congrArg Multiplicative.ofAdd (param_add P g h)

theorem scalar (g : (projection P).ker) :
    ∃ t : Parameters O, Long O P.u (O.s.σ t.val) g.val.val.val := by
  have e : param P g.val = 0 := Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp g.property)
  have a := spec P g.val
  rw [e] at a
  obtain ⟨c,l⟩ := a
  have t := l.long
  have p := t.admits (singular_u P) (nz_u P) (inside O g.val.val.property)
  have r : Admissible O (O.s.σ c) := by
    constructor
    · change O.s.σ c = O.s.η * O.s.σ (O.s.σ c)
      rw [O.s.invol,mul_comm,p.equation]
    intro k
    rw [p.marked k,map_zero]
  refine ⟨⟨_,r⟩,?_⟩
  change Long O P.u (O.s.σ (O.s.σ c)) _
  rwa [O.s.invol]

theorem size [Finite K] : Nat.card (group P) ≤ Nat.card R * width O := by
  letI := Implementer.finiteLinear K V
  choose t h using scalar P
  have i : Function.Injective t := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    rw [h x,h y,e]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective t i))
  apply label_count _ id Function.injective_id (param P)
  intro x y e
  have b : projection P x = projection P y := congrArg Multiplicative.ofAdd e
  rw [MonoidHom.mem_ker,id_eq,id_eq,map_mul,map_inv,b,inv_mul_cancel]

end QIso.Supplement.SmallDegree
