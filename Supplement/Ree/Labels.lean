import Supplement.Ree.Conjugation
import Supplement.Index.Choices
import Quasigroup.TraceCharacters

/-!
# Characters on the two-coordinate subgroup

A character nontrivial on the last coordinate detects the
diagonal parameter. Once it is known, evaluation on the middle
coordinate detects the shear.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

abbrev Plane (F : Type v) := Multiplicative (F × F)

def cell (y z : K) : Plane K := Multiplicative.ofAdd (y,z)

omit [CharP K 3] in
theorem cell_add (x y t u : K) : cell (x+y) (t+u) = cell x t * cell y u := rfl

def embed : Plane K →* group S := MonoidHom.mk'
  (fun z => plane S z.toAdd.1 z.toAdd.2) (fun _ _ => (plane_mul S _ _ _ _).symm)

@[simp] theorem embed_cell (y z : K) : embed S (cell y z) = plane S y z := rfl

def move (a : Kˣ) (t : K) : Plane K →* Plane K := MonoidHom.mk'
  (fun p => cell (middle S a*p.toAdd.1) (high S a*(p.toAdd.2 + t*p.toAdd.1))) (by
    intro p q
    change cell (middle S a*(p.toAdd.1+q.toAdd.1))
      (high S a*((p.toAdd.2+q.toAdd.2)+t*(p.toAdd.1+q.toAdd.1))) = _
    rw [←cell_add]
    congr 1 <;> ring)

theorem move_apply (a : Kˣ) (t y z : K) :
    move S a t (cell y z) = cell (middle S a*y) (high S a*(z+t*y)) := rfl

theorem conjugate (a : Kˣ) (t : K) (p : Plane K) :
    embed S (move S a t p) = MulAut.conj (S.chart.D a * S.chart.U (t,0,0)) (embed S p) := by
  obtain ⟨⟨y,z⟩,rfl⟩ := Multiplicative.ofAdd.surjective p
  change embed S (move S a t (cell y z)) = MulAut.conj _ (embed S (cell y z))
  rw [move_apply,embed_cell,embed_cell,map_mul,MulAut.mul_apply,MulAut.conj_apply,
    MulAut.conj_apply,shear,dilate]

universe w
variable {B : Type w} [CommGroup B]

theorem detect (χ : Plane K →* B) (n : χ (cell 0 1) ≠ 1) :
    Function.Injective (fun p : Kˣ × K => χ.comp (move S p.1 p.2)) := by
  let f (z : K) := χ (cell 0 z)
  have l : Index.AdditiveLabel f := by
    intro x y
    change χ (cell 0 (x+y)) = χ (cell 0 x)*χ (cell 0 y)
    rw [←map_mul,←cell_add,zero_add]
  rintro ⟨a,t⟩ ⟨b,u⟩ e
  have j (y z : K) : χ (move S a t (cell y z)) = χ (move S b u (cell y z)) :=
    DFunLike.congr_fun e _
  have k : a = b := by
    apply Units.ext
    apply high_injective S
    apply Index.separates l ⟨1,n⟩
    intro x
    simpa [move_apply,f] using j 0 x
  subst b
  have r : high S a*t = high S a*u := by
    apply Index.separates l ⟨1,n⟩
    intro x
    have h := j x 0
    rw [move_apply,move_apply,zero_add,zero_add,←mul_assoc,←mul_assoc] at h
    apply mul_left_cancel (a := χ (cell (middle S a*x) 0))
    simp only [f,←map_mul,←cell_add,zero_add,add_zero]
    exact h
  rw [mul_left_cancel₀ (mt (high_eq_zero S).mp a.ne_zero) r]

end QIso.Supplement.Ree
