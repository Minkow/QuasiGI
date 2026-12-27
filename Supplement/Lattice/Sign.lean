import Supplement.Lattice.Form

/-!
# Signs of integral roots

When distinct basis vectors have nonpositive inner product, a root
has coefficients of one sign. Evenness of the lattice is derived
from the diagonal entries.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Form
variable (P : Form I)

def Obtuse : Prop := ∀ i j, i ≠ j → P.B (simple i) (simple j) ≤ 0

variable [Fintype I]

theorem even_norm (x : Vector I) : ∃ k : ℤ, P.B x x = 2*k := by
  suffices ∀ s : Finset I, ∃ k : ℤ,
      P.B (∑ i ∈ s, x i • simple i) (∑ i ∈ s, x i • simple i) = 2*k by
    simpa only [expand] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s h ih =>
    obtain ⟨k,e⟩ := ih
    let y : Vector I := ∑ j ∈ s, x j • simple j
    change P.B y y = 2*k at e
    refine ⟨x i * x i + P.B y (x i • simple i) + k,?_⟩
    rw [sum_insert h]
    change P.B (x i • simple i + y) (x i • simple i + y) = _
    rw [map_add P.B,AddMonoidHom.add_apply,map_add,map_add (P.B y),P.symm _ y,e,
      map_zsmul,map_zsmul P.B,AddMonoidHom.smul_apply,P.base]
    simp only [zsmul_eq_mul,Int.cast_id]
    ring

theorem minimum {x : Vector I} (h : x ≠ 0) : 2 ≤ P.B x x := by
  obtain ⟨k,t⟩ := P.even_norm x
  have c := P.positive x h
  omega

theorem left_expand (x y : Vector I) : P.B x y = ∑ i, x i * P.B (simple i) y := by
  have h := congrArg (P.B y) (expand x)
  rw [P.symm,←h,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul,zsmul_eq_mul,Int.cast_id,P.symm]

theorem disjoint (o : P.Obtuse) {x y : Vector I} (a : 0 ≤ x) (b : 0 ≤ y)
    (h : ∀ i, x i = 0 ∨ y i = 0) : P.B x y ≤ 0 := by
  rw [left_expand]
  apply sum_nonpos
  intro i _
  rcases h i with e|e
  · rw [e,zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (a i)
  rw [P.symm,P.left_expand]
  apply sum_nonpos
  intro j _
  by_cases f : j = i
  · rw [f,e,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (b j) (o j i f)

theorem sign (o : P.Obtuse) {x : Vector I} (e : P.Root x) : 0 ≤ x ∨ x ≤ 0 := by
  let y : Vector I := fun i => max (x i) 0
  let z : Vector I := fun i => max (-x i) 0
  have a : 0 ≤ y := fun i => le_max_right _ _
  have b : 0 ≤ z := fun i => le_max_right _ _
  have d : x = y-z := by
    funext i
    change x i = max (x i) 0 - max (-x i) 0
    omega
  by_cases p : y = 0
  · right
    rw [d,p,zero_sub]
    exact neg_nonpos.mpr b
  by_cases q : z = 0
  · left
    rwa [d,q,sub_zero]
  have f := P.disjoint o a b (fun i => by dsimp [y,z]; omega)
  have g := P.minimum p
  have k := P.minimum q
  rw [d,Root,map_sub P.B,AddMonoidHom.sub_apply,map_sub,map_sub,P.symm z y] at e
  omega

end Form

end QIso.Supplement.SimplyLaced
