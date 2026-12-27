import Supplement.Mirror.Result

/-!
# A quadratic form on a small untwisted model

In odd characteristic an unmarked symmetric form supplies half
its diagonal as a quadratic form. In characteristic two we use
the given marking throughout.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MinusSix
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w z u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

structure Ordinary (O : Model K V) : Prop where
  id : ∀ a, O.s.σ a = a
  sign : -O.s.η = 1
  odd : O.marked = false → (2 : K) ≠ 0

def Q (O : Model K V) (x : V) := if O.marked then O.q x else O.B x x / 2

theorem Ordinary.restrict (r : Ordinary O) (P : Pair O) : Ordinary P.residual :=
  ⟨r.id,r.sign,r.odd⟩

theorem Ordinary.swap (r : Ordinary O) (x y : V) : O.B y x = O.B x y := by
  rw [O.B.swap x y,O.sign,O.twist,r.sign,r.id,one_mul]

theorem Ordinary.left_scale (r : Ordinary O) (a : K) (x y : V) :
    O.B (a • x) y = a * O.B x y := by rw [O.B.scale_left,O.twist,r.id]

theorem Ordinary.mark (r : Ordinary O) (x : V) : O.B x x = 2 * Q O x := by
  cases m : O.marked with
  | true => simpa [Q,m] using O.self m x
  | false => simp only [Q,m,Bool.false_eq_true,if_false,mul_div_cancel₀ _ (r.odd m)]

theorem marked (O : Model K V) (x : V) (m : O.marked = true) :
    O.q x = Q O x := by simp [Q,m]

theorem Ordinary.zero (r : Ordinary O) (p : Q O x = 0) : O.N x = 0 := by
  unfold Model.N
  split
  · exact (marked O x ‹_›).trans p
  rw [r.mark,p,mul_zero]

theorem Ordinary.double (r : Ordinary O) (x y : V) :
    Q O (x+y) = Q O x + Q O y + O.B x y := by
  cases m : O.marked with
  | true => simp only [Q,m,if_true,(O.extra m).2.2]
  | false =>
    apply mul_left_cancel₀ (r.odd m)
    rw [←r.mark,O.B.add_left,O.B.add,O.B.add,r.swap x y,r.mark x,r.mark y]
    ring

theorem Ordinary.scale (r : Ordinary O) (a : K) (x : V) :
    Q O (a • x) = a*a*Q O x := by
  cases m : O.marked with
  | true => simp only [Q,m,if_true,(O.extra m).2.1]
  | false =>
    apply mul_left_cancel₀ (r.odd m)
    rw [←r.mark,r.left_scale,O.B.scale,r.mark x]
    ring

theorem Ordinary.sub (r : Ordinary O) (x y : V) :
    Q O (x-y) = Q O x + Q O y - O.B x y := by
  rw [sub_eq_add_neg,r.double,←neg_one_smul K y,r.scale,O.B.scale]
  ring

theorem singular (s : Singular O x) : Q O x = 0 := by simp [Q,s.1,s.2]

theorem Ordinary.allowed (r : Ordinary O) (n : Q O x ≠ 0) :
    O.B.allowed x (Q O x) :=
  ⟨n,by rw [r.mark,O.sign,O.twist,r.sign,r.id,one_mul,two_mul]⟩

theorem Ordinary.no_long (r : Ordinary O) : FixedPair.NoLong O := by
  cases m : O.marked with
  | true => exact fun _ p => p.marked m
  | false => exact Mirror.no_long (r.odd m) r.id r.sign

end QIso.Supplement.MinusSix
