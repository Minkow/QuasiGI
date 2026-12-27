import Supplement.MixedPair.Torus

/-!
# The two lengths in the Cartan table

The only multipliers involving both fields are the inclusion
on one side of the double edge, and the square or the relative
norm on the other. Both positive and negative actions enter
the rotation calculation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

namespace Axes
variable (S : Axes F K G)

structure Cartan (i : Fˣ → Kˣ) (N : Kˣ → Fˣ) : Prop where
  one : ∀ a, S.Labels (S.A.scale a) (a^2) a⁻¹ 1 1
  two : ∀ b, S.Labels (S.B.scale b) b⁻¹ (b^2) (i b)⁻¹ 1
  three : ∀ c, S.Labels (S.C.scale c) 1 (N c)⁻¹ (c^2) c⁻¹
  four : ∀ d, S.Labels (S.D.scale d) 1 1 d⁻¹ (d^2)

theorem Cartan.stable {S : Axes F K G} {i : Fˣ → Kˣ} {N : Kˣ → Fˣ}
    (h : S.Cartan i N) : S.Stable :=
  ⟨fun _ => (h.one _).diagonal,fun _ => (h.two _).diagonal,
    fun _ => (h.three _).diagonal,fun _ => (h.four _).diagonal⟩

def Split (S : Axes F F G) := S.Cartan id (fun a => a^2)

def Twisted [Algebra F K] :=
  S.Cartan (Units.map (algebraMap F K).toMonoidHom) (Hexagon.norm F)

theorem scalar_period [Finite F] (R : Axis F G) (a : Fˣ) :
    R.scale a ^ Nat.card F = R.scale a := by
  let φ : Fˣ →* G :=
    ⟨⟨R.scale,Weight.scale_one R⟩,Weight.scale_mul R⟩
  have h : (φ a)^Nat.card Fˣ = 1 := by
    rw [←map_pow,pow_card_eq_one',map_one]
  have e : Nat.card F = Nat.card Fˣ + 1 := by
    rw [Nat.card_units,Nat.sub_add_cancel (Nat.card_pos (α := F))]
  change (φ a)^Nat.card F = φ a
  rw [e,pow_succ,h,one_mul]

theorem constant {g h : G} {n : ℕ} {S : Axes F K G} (c : S.Central h) (d : S.Diagonal g)
    (u : g ^ n = g) (v : h ^ n = h) : (g*h) ^ n = g*h := by
  rw [(c _ d).mul_pow,u,v]

theorem upper_period [Finite K] [Algebra F K] (R : Axis F G) :
    R.X 1 ^ Nat.card K = 1 := by
  have z : (Nat.card K : F) = 0 := by
    apply (algebraMap F K).injective
    letI := Fintype.ofFinite K
    rw [map_natCast,map_zero,Nat.card_eq_fintype_card,Nat.cast_card_eq_zero]
  rw [R.pow,z,R.zero]

end Axes

end QIso.Supplement.MixedPair
