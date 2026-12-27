import Supplement.Pivot.Assemble
import Quasigroup.LinePart

/-!
# One-dimensional motions with a quadratic refinement

The condition on the denominator in the marked case is essential
when the alternating polar form does not determine the quadratic form.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

def Moves (O : Model K V) (x : V) (a : K) (g : V ≃ₗ[K] V) : Prop :=
  ∀ y, g y = y - (O.B x y / a) • x

theorem Moves.fixes (r : Moves O x a g) (p : O.B x w = 0) : g w = w := by
  rw [r,p,zero_div,zero_smul,sub_zero]

theorem Moves.conj (r : Moves O x a g) (i : h ∈ fullGroup O) :
    Moves O (h x) a (h*g*h⁻¹) := by
  intro w
  obtain ⟨u,rfl⟩ := h.surjective w
  rw [LinearEquiv.mul_apply,show h⁻¹ (h u) = u from h.symm_apply_apply u,LinearEquiv.mul_apply,r,map_sub,
    map_smul,i.1]

variable [Finite V]

theorem reflect (r : O.B.allowed x a) (s : O.marked = true → O.q x = a) :
    ∃ g ∈ fullGroup O, Moves O x a g := by
  let g := O.B.move x a r
  have e : Moves O x a g := fun _ => rfl
  refine ⟨g,⟨O.B.contained (O.B.move_mem r),?_⟩,e⟩
  intro y
  cases m : O.marked with
  | false => rw [(O.plain m).1]; rfl
  | true =>
    obtain ⟨k,l,p⟩ := O.extra m
    rw [e,sub_eq_add_neg,←neg_smul,p,l,s m,O.B.scale,O.B.swap x y,
      O.sign,O.twist,k.identity,k.eta,neg_neg,one_mul]
    have n := r.1
    field_simp
    ring

theorem match_line (same : O.B x x = O.B y y) (mark : O.q x = O.q y)
    (n : O.B (x-y) x ≠ 0) : ∃ g ∈ fullGroup O, g x = y ∧
      ∀ z, O.B x z = 0 → O.B y z = 0 → g z = z := by
  have b := O.B.denominator same n
  have q : O.marked = true → O.q (x-y) = O.B (x-y) x := by
    intro m
    have k := (O.extra m).2.2 (x-y) y
    rw [sub_add_cancel,mark] at k
    rw [←sub_add_cancel x y] at k ⊢
    simp only [add_sub_cancel_right] at k ⊢
    rw [O.B.add,O.self m]
    linear_combination k
  obtain ⟨g,i,r⟩ := reflect b q
  refine ⟨g,i,by rw [r,div_self n,one_smul,sub_sub_cancel],fun z u v => ?_⟩
  exact r.fixes (by rw [O.B.sub_left,u,v,sub_zero])

end QIso.Supplement.Mirror
