import Supplement.MinusSix.Coordinates

/-!
# Five points of equal quadratic distance in the four-space

Write the points in two pairs. The first pair changes a plane
coordinate, the second a residual coordinate. Adjoin the origin
only after checking the distances between the pairs.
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

abbrev I := ZMod 5

def Simplex (O : Model K V) (z : I → V) (a : K) :=
  ∀ i j, i ≠ j → Q O (z i-z j) = a

private def points (x y v w : V) : Option (Bool ⊕ Bool) → V
  | none => 0
  | some (.inl false) => x
  | some (.inl true) => y
  | some (.inr false) => v
  | some (.inr true) => w

theorem assemble (r : Ordinary O) (h : Q O x = a) (l : Q O y = a)
    (u : Q O z = a) (v : Q O w = a) (p : Q O (x-y) = a) (q : Q O (z-w) = a)
    (e : Q O (x-z) = a) (f : Q O (x-w) = a) (g : Q O (y-z) = a)
    (k : Q O (y-w) = a) : ∃ t, Simplex O t a := by
  let M := Bool ⊕ Bool
  let b := points x y z w
  have n (i : M) : Q O (b (some i)) = a := by
    rcases i with (i|i) <;> cases i
    · exact h
    · exact l
    · exact u
    exact v
  have cross (i j : Bool) : Q O (b (some (.inl i))-b (some (.inr j))) = a := by
    cases i <;> cases j
    · exact e
    · exact f
    · exact g
    exact k
  have side (c : Bool → V) (m : Q O (c false - c true) = a)
      (i j : Bool) (t : i ≠ j) : Q O (c i-c j) = a := by
    cases i <;> cases j
    · exact (t rfl).elim
    · exact m
    · exact (opposite r _ _).trans m
    exact (t rfl).elim
  let d : I ≃ Option M := Fintype.equivOfCardEq (by simp [I,M,ZMod.card])
  refine ⟨b ∘ d,fun i j ne => ?_⟩
  have t := d.injective.ne ne
  change Q O (b (d i) - b (d j)) = a
  generalize d i = s at t ⊢
  generalize d j = t' at t ⊢
  rcases s with _|i
  · rcases t' with _|j
    · exact (t rfl).elim
    rw [opposite r,show b none = 0 from rfl,sub_zero,n]
  rcases t' with _|j
  · rw [show b none = 0 from rfl,sub_zero,n]
  rcases i with (i|i) <;> rcases j with (j|j)
  · exact side (fun i => b (some (.inl i))) p i j (fun y => t (by rw [y]))
  · exact cross i j
  · exact (opposite r _ _).trans (cross j i)
  exact side (fun i => b (some (.inr i))) q i j (fun y => t (by rw [y]))

theorem points_exist (r : Ordinary O) (s : Small K) (P : Pair O)
    {x y : P.part.rest} (p : Q P.residual y = -Q P.residual x)
    (q : P.residual.B x y = -Q P.residual x) : ∃ u, Simplex O u (Q P.residual x) := by
  obtain ⟨z,m,b,c,d⟩ := triangle (r.restrict P) s p q
  let a := Q P.residual x
  apply assemble r (x := P.part.split ((3,-2*a),x)) (y := P.part.split ((2,-3*a),x))
    (z := P.part.split ((2,-2*a),y)) (w := P.part.split ((2,-2*a),z))
  · rw [split r]
    linear_combination -a*s.six
  · rw [split r]
    linear_combination -a*s.six
  · rw [split r,p]
    linear_combination -a*s.six
  · rw [split r,m]
    linear_combination -a*s.six
  · rw [gap r,self (r.restrict P)]
    unfold a
    ring
  · rw [gap r,d,sub_self,zero_mul,zero_add]
  · rw [gap r,b,sub_self,mul_zero,zero_add]
  · rw [gap r,c,sub_self,mul_zero,zero_add]
  · rw [gap r,b,sub_self,zero_mul,zero_add]
  rw [gap r,c,sub_self,zero_mul,zero_add]

end QIso.Supplement.MinusSix
