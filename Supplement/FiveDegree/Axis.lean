import Supplement.SmallDegree.Recurrence

/-!
# The anisotropic line in an odd-dimensional model

On a regular line every nonzero vector has nonzero self-pairing.
When the involution is trivial, there are at most two vectors
with any prescribed self-pairing.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index SmallDegree

variable (O : Model K V) (d : finrank K V = 1)
include d

theorem regular {x : V} (n : x ≠ 0) : O.B x x ≠ 0 := by
  intro b
  apply n
  apply O.B.reg
  intro y
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one d n y
  rw [O.B.scale,b,mul_zero]

theorem line_level [Finite V] (f : ∀ a, O.s.σ a = a) {x y : V} (b : O.B x x = O.B y y) :
    x = y ∨ x = -y := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  obtain ⟨z,n⟩ := exists_ne (0 : V)
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one d n x
  obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one d n y
  rw [O.B.scale,O.B.scale,O.B.scale_left,O.B.scale_left,O.twist,
    f,f,←mul_assoc,←mul_assoc] at b
  have h : a^2 = c^2 := by rw [sq,sq]; exact mul_right_cancel₀ (regular O d n) b
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact Or.inl (by rw [e])
  exact Or.inr (by rw [e,neg_smul])

omit d in
theorem card_pair {A : Type w} {B : Type u} [Neg B] (g : A → B) (i : Function.Injective g)
    (e : ∀ x y, g x = g y ∨ g x = -g y) : Nat.card A ≤ 2 := by
  cases isEmpty_or_nonempty A with
  | inl _ => simp
  | inr h =>
    obtain ⟨z⟩ := h
    let f (x : A) := decide (g x = g z)
    have a : Function.Injective f := by
      intro x y t
      by_cases p : g x = g z
      · have k : g y = g z := of_decide_eq_true (t.symm.trans (decide_eq_true p))
        exact i (p.trans k.symm)
      have l : g y ≠ g z := fun v => p (of_decide_eq_true (t.trans (decide_eq_true v)))
      exact i (((e x z).resolve_left p).trans ((e y z).resolve_left l).symm)
    exact (Nat.card_le_card_of_injective f a).trans (by simp)

variable [Finite V]

omit [Finite V] in
theorem axis_inj {x : V} (n : x ≠ 0) :
    Function.Injective (fun g : fullGroup O => g.val x) := by
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one d n y
  change g.val x = h.val x at e
  rw [map_smul,map_smul,e]

theorem axis_order (f : ∀ a, O.s.σ a = a) : Nat.card (fullGroup O) ≤ 2 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  exact card_pair _ (axis_inj O d n) (fun g h =>
    line_level O d f ((g.property.1 x x).trans (h.property.1 x x).symm))

theorem axis_general [Finite K] : Nat.card (fullGroup O) ≤ Nat.card K-1 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  let j (g : fullGroup O) : {v : V // v ≠ 0} := ⟨g.val x,fun h => n (g.val.injective (h.trans (map_zero g.val).symm))⟩
  have k := Nat.card_le_card_of_injective j
    (fun _ _ e => axis_inj O d n (congrArg (fun u : {v : V // v ≠ 0} => u.val) e))
  rwa [except_one,Module.natCard_eq_pow_finrank (K := K) (V := V),d,pow_one] at k

end QIso.Supplement.FiveDegree
