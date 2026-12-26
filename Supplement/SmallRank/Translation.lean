import Supplement.PolarPair.Available

/-!
# Translations without a spare plane

Choose the last scalar from the value of the form on the
parameter. A quadratic refinement fixes this scalar uniquely.
The argument uses no restriction on the dimension.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Isometry
open Polar hiding step
open PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open Recognition
variable {x w : V} {t : K}

theorem choice_scalar (O : Model K V) (w : V) :
    ∃ t, O.B w w + (O.s.σ t - t * O.s.η) = 0 ∧ (O.marked = true → t = -O.q w) := by
  cases m : O.marked with
  | false =>
    obtain ⟨a,h⟩ := (O.plain m).2 w
    refine ⟨O.s.σ a,?_,by simp⟩
    rw [O.s.invol,mul_comm (O.s.σ a),←add_sub_assoc]
    exact h
  | true =>
    have k := (O.extra m).1
    refine ⟨-O.q w,?_,fun _ => rfl⟩
    rw [O.self m,k.identity,k.eta]
    ring

theorem preserve_form (s : Singular O x) (p : O.B x w = 0)
    (c : O.B w w + (O.s.σ t - t * O.s.η) = 0) (v z : V) :
    O.B (shift O x t v + step O x w v) (shift O x t z + step O x w z) = O.B v z := by
  have i (v z : V) : O.B (shift O x t v) (step O x w z) = O.B v (step O x w z) := by
    rw [shift,O.B.add_left,O.B.scale_left,step_orth O x w s.1 p,mul_zero,add_zero]
  have j (v z : V) : O.B (step O x w v) (shift O x t z) = O.B (step O x w v) z := by
    rw [shift,O.B.add,O.B.scale,O.B.flip_zero (step_orth O x w s.1 p _),mul_zero,add_zero]
  have k : O.B (step O x w v) (step O x w z) =
      O.s.σ (O.B x v) * (O.B x z * O.B w w) := by
    conv_lhs => lhs; rw [step]
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,step_orth O x w s.1 p,mul_zero,add_zero,
      step,O.B.add,O.B.scale,O.B.scale,O.B.flip_zero p,mul_zero,add_zero,O.twist]
  rw [O.B.add_left,O.B.add,O.B.add,i,j,k,expansion s]
  linear_combination step_skew O x w v z + O.s.σ (O.B x v) * O.B x z * c

theorem preserve_mark (s : Singular O x) (p : O.B x w = 0)
    (c : O.marked = true → t = -O.q w) (v : V) :
    O.q (shift O x t v + step O x w v) = O.q v := by
  cases m : O.marked with
  | false => rw [(O.plain m).1]; rfl
  | true =>
    obtain ⟨k,a,b⟩ := O.extra m
    rw [b,shift,O.B.add_left,O.B.scale_left,step_orth O x w s.1 p,mul_zero,add_zero,
      b,a,s.2,O.B.scale,step,b,a,a,s.2,O.B.scale,O.B.scale_left,O.B.flip_zero p,
      O.B.add,O.B.scale,O.B.scale,O.B.swap x v,O.B.swap w v,O.twist,O.sign,
      k.eta,k.identity,k.identity,k.identity,c m]
    ring

theorem translation [Finite V] (s : Singular O x) (p : O.B x w = 0) :
    HasSlide (fullGroup O) O x w := by
  obtain ⟨t,h,c⟩ := choice_scalar O w
  let f : V →ₗ[K] V := {
    toFun v := shift O x t v + step O x w v
    map_add' v z := by rw [step_add,shift,shift,shift,O.B.add,mul_add,add_smul]; abel
    map_smul' a v := by
      simp only [RingHom.id_apply,shift,O.B.scale,step_scale,smul_add,smul_smul]
      rw [mul_left_comm] }
  have iso (v z : V) : O.B (f v) (f z) = O.B v z := preserve_form s p h _ _
  have i : Function.Injective f := by
    intro v z e
    apply sub_eq_zero.mp
    apply O.B.reg
    intro y
    rw [O.B.sub_left,←iso v y,←iso z y,e,sub_self]
  let g := LinearEquiv.ofBijective f ⟨i,Finite.surjective_of_injective i⟩
  refine ⟨g,⟨iso,preserve_mark s p c⟩,t,fun v => ?_⟩
  exact add_right_comm v ((t * O.B x v) • x) (step O x w v)

end QIso.Supplement.SmallRank
