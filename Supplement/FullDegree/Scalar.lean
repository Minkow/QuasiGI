import Supplement.FullDegree.Parameters

/-!
# The scalar in the commutator

With a quadratic marking a long translation is trivial. Otherwise
the trace produces its coefficient unless every vector is singular
in characteristic two. In that case we can count in hyperbolic coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

def Flat (O : Model K V) := ∀ x, Singular O x

theorem coefficient {t : K} (m : Admits O t) (h : ¬ Flat O ∨ (2 : K) ≠ 0) :
    ∃ a : K, twist O * a + O.s.σ a = t := by
  by_cases n : t = 0
  · exact ⟨0,by rw [map_zero,mul_zero,add_zero,n]⟩
  have l : ∃ c : K, c + O.s.σ c ≠ 0 := by
    by_contra! d
    have r (c : K) := (trace_zero O.s.σ d c).1
    have u : O.s.η = 1 := mul_left_cancel₀ n
      (m.equation.symm.trans ((r t).trans (mul_one t).symm))
    have p : O.marked = false := Bool.eq_false_iff.mpr (fun e => n (m.marked e))
    obtain ⟨q,b⟩ := O.plain p
    rcases h with h|h
    case inr => exact h (by simpa only [map_one,one_add_one_eq_two] using d 1)
    apply h
    intro x
    obtain ⟨a,v⟩ := b x
    change O.B x x + a - O.s.η * O.s.σ a = 0 at v
    rw [r,u,one_mul,add_sub_cancel_right] at v
    exact ⟨v,by rw [q]; rfl⟩
  obtain ⟨c,d⟩ := l
  let z := c / (c + O.s.σ c)
  have e : z + O.s.σ z = 1 := by
    unfold z
    rw [map_div₀,map_add,O.s.invol,add_comm (O.s.σ c) c,←add_div,div_self d]
  exact ⟨O.s.σ t*z,by rw [←mul_assoc,m.fixed,map_mul,O.s.invol,←mul_add,e,mul_one]⟩

theorem scalar_formula {x y z : V} {c d t a : K} {g j : V ≃ₗ[K] V}
    (u : Singular O x) (p : O.B x y = 0) (q : O.B x z = 0)
    (l : Slide O x y c g) (k : Slide O x z d j)
    (b : O.B y z = a) (r : twist O * a + O.s.σ a = t) : Long O x t ⁅g,j⁆ := by
  have w := l.mul k u p q
  have f := k.mul l u q p
  rw [add_comm z y] at f
  have v := w.difference f u (by rw [O.B.add,p,q,zero_add])
  rw [O.swap y z,b,mul_inv_rev,←mul_assoc] at v
  have s : c+d+twist O*a - (d+c+twist O * -O.s.star a) = t := by
    change c+d+twist O*a - (d+c+twist O * -(O.s.η * O.s.σ a)) = _
    rw [mul_neg,←mul_assoc (twist O) O.s.η,PolarPair.cancel,one_mul,←r]
    ring
  rw [s] at v
  exact v

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V]

theorem commutator_of_parameters (p : 0 < finrank K R)
    (e : ∀ z : R, ∃ g : group P, Param P g.val z)
    (h : ¬ Flat O ∨ (2 : K) ≠ 0) {t : K} (m : Admits O t) :
    ∃ g j : group P, Long O P.u t (⁅g,j⁆.val.val) := by
  obtain ⟨a,r⟩ := coefficient m h
  letI : FiniteDimensional K R := Module.Finite.of_finite
  letI : Nontrivial R := finrank_pos_iff.mp p
  obtain ⟨x,n⟩ := exists_ne (0 : R)
  obtain ⟨y,f⟩ := P.residual.unit n
  let z := a • x
  have b : O.B y.val z.val = a := by
    change P.residual.B y (a • x) = a
    rw [P.residual.B.scale,f,mul_one]
  obtain ⟨g,c,l⟩ := e y
  obtain ⟨j,d,k⟩ := e z
  exact ⟨g,j,scalar_formula (singular_u P) (left P y) (left P z) l k b r⟩

variable [Finite K]

theorem central_commutator (hi : PolarRange O)
    (h : ¬ Flat O ∨ (2 : K) ≠ 0) {t : K} (m : Admits O t) :
    ∃ g j : group P, Long O P.u t (⁅g,j⁆.val.val) :=
  commutator_of_parameters P (by have := hi.dim; have := P.rank; omega)
    (exists_param_range P hi) h m

theorem central_small (d : 3 ≤ finrank K V) (q : 2 < Nat.card K)
    (h : ¬ Flat O ∨ (2 : K) ≠ 0) {t : K} (m : Admits O t) :
    ∃ g j : group P, Long O P.u t (⁅g,j⁆.val.val) :=
  commutator_of_parameters P (by have := P.rank; omega) (arbitrary P q) h m

end QIso.Supplement.FullDegree
