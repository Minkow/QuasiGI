import Supplement.MinusSix.Star

/-!
# Lifting transpositions

The transposition on five letters is the reflection in their
difference. Its denominator is the common quadratic length.
We also construct a lift in the derived group by exchanging the
two pivot lines at the same time.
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

variable {p : I → V} {i j : I}

def reflected (O : Model K V) (x : V) (a : K) (y : V) := y - (O.B x y / a) • x

theorem Simplex.swap_origin (t : Simplex O p a) (r : Ordinary O)
    (n : a ≠ 0) (e : i ≠ j) (k : I) :
    reflected O (p i-p j) a (p k-p j) = p (Equiv.swap i j k) - p i := by
  unfold reflected
  by_cases x : k = i
  · rw [x,Equiv.swap_apply_left,r.mark,t _ _ e,mul_div_cancel_right₀ _ n,two_smul]
    abel
  by_cases y : k = j
  · rw [y,Equiv.swap_apply_right,sub_self,sub_self,O.B.zero_right,zero_div,zero_smul,sub_zero]
  rw [Equiv.swap_apply_of_ne_of_ne x y,t.cross r e y (Ne.symm x),div_self n,one_smul]
  abel

theorem Simplex.swap (t : Simplex O p a) (r : Ordinary O) (n : a ≠ 0) (e : i ≠ j)
    (k l : I) :
    reflected O (p i-p j) a (p k-p l) = p (Equiv.swap i j k) - p (Equiv.swap i j l) := by
  have y := congrArg₂ (· - ·) (t.swap_origin r n e k) (t.swap_origin r n e l)
  dsimp only at y
  rw [sub_sub_sub_cancel_right] at y
  rw [←y,reflected,reflected,reflected,O.B.sub_right,O.B.sub_right,O.B.sub_right,
    sub_div,sub_div,sub_div,sub_smul,sub_smul,sub_smul]
  abel

variable {p : I → P.part.rest}

def Acts (p : I → P.part.rest) (g : V ≃ₗ[K] V) (f : I → I) : Prop :=
  ∀ k l, g (p k - p l).val = (p (f k)-p (f l)).val

theorem Acts.mul {α β : I → I} (u : Acts p g α) (v : Acts p h β) :
    Acts p (g*h) (α ∘ β) := by
  intro k l
  rw [LinearEquiv.mul_apply,v,u]
  rfl

theorem Simplex.axis (t : Simplex P.residual p a) (r : Ordinary O)
    (n : a ≠ 0) (e : i ≠ j) :
    O.B.allowed (p i - p j).val a ∧ (O.marked = true → O.q (p i - p j).val = a) := by
  have h : Q O (p i-p j).val = a := t i j e
  rw [←h]
  exact ⟨r.allowed (by rwa [h]),marked _ _⟩

theorem Simplex.transposition [Finite V] (t : Simplex P.residual p a) (r : Ordinary O)
    (n : a ≠ 0) (e : i ≠ j) :
    ∃ g ∈ fullGroup O, g P.u = P.u ∧ g P.v = P.v ∧ Acts p g (Equiv.swap i j) := by
  obtain ⟨u,v⟩ := t.axis r n e
  obtain ⟨g,m,b⟩ := Mirror.reflect u v
  refine ⟨g,m,b.fixes (O.B.flip_zero (left _ _)),b.fixes (O.B.flip_zero (right _ _)),?_⟩
  intro k l
  rw [b]
  exact congrArg Subtype.val (t.swap (r.restrict P) n e k l)

theorem Simplex.across [Finite V] [Finite K] (t : Simplex P.residual p a)
    (r : Ordinary O) (n : a ≠ 0) (hi : PolarRange O) (e : i ≠ j) :
    ∃ g, Mirror.Across P g ∧ Acts p g (Equiv.swap i j) := by
  obtain ⟨u,v⟩ := t.axis r n e
  have h : p i-p j ≠ 0 := by
    intro b
    have s := t i j e
    rw [sub_eq_zero.mp b,self (r.restrict P)] at s
    exact n s.symm
  obtain ⟨g,m,b⟩ := Mirror.opposite hi h u v (by rw [O.sign,O.twist,r.sign,r.id,one_mul])
  refine ⟨g,m,fun k l => b _ _ ?_⟩
  have f := t.swap (r.restrict P) n e (Equiv.swap i j k) (Equiv.swap i j l)
  rw [Equiv.swap_apply_self,Equiv.swap_apply_self] at f
  exact congrArg Subtype.val f.symm

end QIso.Supplement.MinusSix
