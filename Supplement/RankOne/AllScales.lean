import Supplement.RankOne.Diagonal
import Supplement.PolarIndex.Axis

/-!
# All weights of a unitary three-space

The exchange construction first gives the weights outside
the fixed field. A quotient of two such weights gives each
nonzero fixed scalar. The last coordinate is forced by the
determinant, so these fixed weights are genuine axis dilations.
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

variable [Finite K] [Finite V]

omit [Finite V] in
theorem enough_scalars (t : Twisted O.s) : 2 < Nat.card K := by
  obtain ⟨c,h⟩ := t
  have n : c ≠ 0 := FixedPair.nonzero h
  letI : Nontrivial Kˣ := ⟨⟨Units.mk0 c n,1,fun e => h (by
    have a : c = 1 := congrArg Units.val e
    rw [a,map_one])⟩⟩
  have w : 1 < Nat.card Kˣ := Finite.one_lt_card
  rw [Nat.card_units] at w
  omega

theorem twisted_parameters (P : Pair O) (dim : finrank K V = 3)
    (t : Twisted O.s) : ParametersAt O := by
  refine Or.inr ⟨dim.ge,enough_scalars t,Or.inl ?_⟩
  intro f
  have m : finrank K P.part.rest = 1 := by have := P.rank; omega
  letI : FiniteDimensional K P.part.rest := Module.Finite.of_finite
  letI : Nontrivial P.part.rest := finrank_pos_iff.mp (by omega : 0 < finrank K P.part.rest)
  obtain ⟨u,n⟩ := exists_ne (0 : P.part.rest)
  exact PolarIndex.regular P.residual m n (f u.val).1

variable (C : Chart O 1)
local notation "P₀" => planePair C 0

theorem all_scales (dim : finrank K V = 3) (b : Anisotropic C)
    (t : Twisted O.s) (n : a ≠ 0) : ∃ g, Weights P₀ g a := by
  have p : 0 < finrank K C.W := by have := C.rank; omega
  have r := twisted_parameters P₀ dim t
  by_cases f : O.s.σ a = a
  · obtain ⟨c,k⟩ := t
    have h : O.s.σ (a*c) ≠ a*c := by
      rw [map_mul,f]
      exact fun e => k (mul_left_cancel₀ n e)
    obtain ⟨u,j⟩ := nonfixed C p b r h
    obtain ⟨v,w⟩ := nonfixed C p b r k
    have l := j.prod w.inv
    rw [mul_assoc,mul_inv_cancel₀ w.nz,mul_one] at l
    exact ⟨_,l⟩
  exact nonfixed C p b r f

theorem fixed_axis (dim : finrank K V = 3) (b : Anisotropic C)
    (t : Twisted O.s) (h : AllWeights P₀ H) (a : Kˣ) (f : O.s.σ a = (a : K)) :
    axis P₀ a ∈ H := by
  obtain ⟨g,s⟩ := all_scales C dim b t a.ne_zero
  obtain ⟨l,u,w⟩ := third P₀ dim s.mem s.left s.right
  rw [f,mul_inv_cancel₀ a.ne_zero,one_mul] at u
  have x : g = axis P₀ a := by
    ext y
    have j := (P₀).recover y
    rw [(P₀).part.apply] at j
    change ((P₀).read y).1 • (P₀).u + ((P₀).read y).2 • (P₀).v +
      ((P₀).project y).val = y at j
    rw [←j,map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
      s.left,s.right,LowPolar.first,LowPolar.second,f,Units.val_inv_eq_inv_val,
      w,←u,one_smul,axis_perp _ _ _ (FullDegree.left _ _) (FullDegree.right _ _)]
  exact x ▸ h _ _ s

end QIso.Supplement.RankOne
