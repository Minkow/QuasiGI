import Supplement.Ree.Conjugation

/-!
# The two-coordinate subgroup

Conjugation by a translation followed by a diagonal map
implements a shear followed by scaling.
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

end QIso.Supplement.Ree
