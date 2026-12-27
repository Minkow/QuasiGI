import Supplement.Index.Implementations
import Supplement.LowPolar.Fixed
import Supplement.Faces.Semilinear
import Supplement.Index.LastPlane
import Supplement.PolarIndex.Plane

/-!
# Order bounds for automorphisms of classical quotients

Linear transformations implementing a quotient automorphism are
counted with all their nonzero scalar multiples. This absorbs the
cost of the field twist. In the polar case the multipliers are fixed by the field involution. Equality
of the multipliers forces the ratio to preserve the original form,
including the quadratic marking in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Subgroup Isometry Sesqui Outer
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
open Polar

variable [Finite V] [Finite K] {J : Subgroup (V ≃ₗ[K] V)}

theorem all_realized (r : Classical K V J) (hi : 9 ≤ finrank K V) :
    ∀ a, Realizes (⁅J,J⁆ : Subgroup _).subtype a := by
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  exact realizations r hi p

theorem matrix_order [Nontrivial V] (T : Subgroup (V ≃ₗ[K] V)) :
    Nat.card Kˣ * Nat.card (Matrices T) ≤ Nat.card K ^ (finrank K V ^ 2) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Finite (V →ₗ[K] V) := Module.finite_of_finite K
  choose f _ s using fun a : Matrices T => a.property
  have d := Nat.card_le_card_of_injective _
    (projective_matrices T f s)
  rwa [Nat.card_prod,Module.natCard_eq_pow_finrank (K := K) (V := V →ₗ[K] V),finrank_linearMap K K,←sq] at d

theorem linear_order [Nontrivial V] (T : Subgroup (V ≃ₗ[K] V)) (h : ∀ a, Realizes T.subtype a) :
    Nat.card (MulAut (T ⧸ center T)) ≤ 2 * Nat.card K ^ (finrank K V ^ 2) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := Implementer.finiteLinear K V
  exact (graph_cost _ h).trans (Nat.mul_le_mul_left _ ((field_units T).trans (matrix_order T)))

variable (O : Model K V)

theorem fixed_multipliers (hi : Recognition.PolarRange O) :
    Nat.card Kˣ * Nat.card (Matrices (Recognition.Derived O)) ≤
      Nat.card (LowPolar.fixedUnits O.s) * Nat.card (fullGroup O) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by have := hi.dim; omega : 0 < finrank K V)
  letI := Implementer.finiteLinear K V
  let T := Recognition.Derived O
  choose r _ e using fun a : Matrices T => a.property
  let f (x : Kˣ × Matrices T) := (r x.2).trans (LinearEquiv.smulOfUnit x.1)
  have inj : Function.Injective f := fun _ _ h =>
    projective_matrices T r e (congrArg LinearEquiv.toLinearMap h)
  have s (x : Kˣ × Matrices T) : Implements x.2.val (f x).toAddEquiv := by
    intro g
    obtain ⟨w,p,j⟩ := e x.2 g
    refine ⟨w,p,fun y => ?_⟩
    change x.1.val • r x.2 (g.val y) = w.val (x.1.val • r x.2 y)
    change ∀ v, r x.2 (g.val v) = w.val (r x.2 v) at j
    rw [j,map_smul]
  choose c t using fun a => Implements.multiplier (s a) O.B
    ((Recognition.inside O).trans inf_le_left) (separated_range O hi)
  have m (b : Kˣ × Matrices T) : c b ≠ 0 := by
    obtain ⟨u,n⟩ := exists_ne (0 : V)
    obtain ⟨v,l⟩ := O.unit n
    intro z
    have k := t b ((f b).symm v) ((f b).symm u)
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,l,z,zero_mul] at k
    exact one_ne_zero k
  have fixed (b : Kˣ × Matrices T) : O.s.σ (c b) = c b := by
    obtain ⟨u,n⟩ := exists_ne (0 : V)
    obtain ⟨v,l⟩ := O.unit n
    have k := O.swap (f b v) (f b u)
    rw [t,t,O.swap v u,l,mul_one] at k
    change c b * -(O.s.η * O.s.σ 1) = -(O.s.η * O.s.σ (c b)) at k
    rw [map_one,mul_one,mul_neg,neg_inj,mul_comm] at k
    exact (mul_left_cancel₀ (PolarPair.eta_ne O) k).symm
  let label (b : Kˣ × Matrices T) : LowPolar.fixedUnits O.s :=
    ⟨Units.mk0 (c b) (m b),(Hyperbolic.divU_iff _ _).mpr (fixed b)⟩
  rw [←Nat.card_prod]
  apply label_count (fullGroup O) f inj label
  intro a b h
  have e : c a = c b := congrArg (fun u : LowPolar.fixedUnits O.s => u.val.val) h
  apply fixed_refinement O hi ((s b).inv.mul (s a))
  intro v w
  apply mul_left_cancel₀ (m b)
  rw [←t b,LinearEquiv.mul_apply,LinearEquiv.mul_apply]
  change O.B (f b ((f b).symm _)) (f b ((f b).symm _)) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,t,e]

theorem similitudes (hi : Recognition.PolarRange O) :
    Nat.card (Matrices (Recognition.Derived O)) ≤ Nat.card (fullGroup O) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := Kˣ))
  exact (fixed_multipliers O hi).trans
    (Nat.mul_le_mul_right _ (LowPolar.fixedUnits O.s).card_le_card_group)

variable (hi : 5 ≤ finrank K V)
include hi

theorem semi_bound :
    Nat.card (Faces.semi O) ≤ Nat.card Kˣ * Nat.card (fullGroup O) := by
  letI := Implementer.finiteLinear K V
  exact (field_units (Recognition.Derived O)).trans (Nat.mul_le_mul_left _ (similitudes O (.inl hi)))

theorem from_five :
    Nat.card (MulAut (Projectivization (fullGroup O))) ≤
      3 * (Nat.card Kˣ * Nat.card (fullGroup O)) := by
  letI := Implementer.finiteLinear K V
  exact (Faces.semi O).index_mul_card.ge.trans
    (Nat.mul_le_mul (Faces.index hi O) (semi_bound O hi))

omit hi in
theorem polar_units (high : 9 ≤ finrank K V) (r : Classical K V (fullGroup O)) :
    Nat.card (MulAut (Projectivization (fullGroup O))) ≤
      Nat.card Kˣ * Nat.card (fullGroup O) := by
  letI := Implementer.finiteLinear K V
  let T := Recognition.Derived O
  have d (a : MulAut (Projectivization (fullGroup O))) : Direct T.subtype a := by
    rcases all_realized r high a with m|m
    · exact m
    have u := m.comp (dual_by_form O.B ((Recognition.inside O).trans inf_le_left))
    rwa [mul_one] at u
  have b := Nat.card_le_card_of_injective (fun a => (⟨a,d a⟩ : Straight T))
    (fun _ _ h => congrArg Subtype.val h)
  exact b.trans (semi_bound O (by omega))

omit hi in
theorem ten_order (r : Classical K V (fullGroup O)) (d : finrank K V = 10) (q : Nat.card K = 2) :
    Nat.card (MulAut (Projectivization (fullGroup O))) ≤ 3 * 2^53 := by
  letI := Implementer.finiteLinear K V
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  have h := polar_units O (by omega) r
  rw [Nat.card_units,q,show 2-1 = 1 from rfl,one_mul] at h
  exact h.trans ((card_le_of_le (show fullGroup O ≤ O.B.iso from inf_le_left)).trans
    (ten_form_order P q d))

theorem polar_order :
    Nat.card (MulAut (Projectivization (fullGroup O))) ^ 2 ≤
      Nat.card K ^ (finrank K V * (finrank K V+1)+4) := by
  letI := Implementer.finiteLinear K V
  have q : 2 ≤ Nat.card K := Finite.one_lt_card
  have a : 3 * Nat.card Kˣ ≤ Nat.card K ^ 2 := by
    rw [Nat.card_units]
    have h : Nat.card K - 1 + 1 = Nat.card K := by omega
    nlinarith
  have m : Nat.card (fullGroup O) ≤ Nat.card O.B.iso := card_le_of_le inf_le_left
  have r := from_five O hi
  rw [←mul_assoc] at r
  have h := Nat.pow_le_pow_left (r.trans (Nat.mul_le_mul a m)) 2
  rw [mul_pow,←pow_mul] at h
  rw [pow_add,mul_comm]
  exact h.trans (Nat.mul_le_mul_left _ (form_order O.B))

end QIso.Supplement.Index
