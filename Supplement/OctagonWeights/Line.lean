import Supplement.OvoidPanel.Wing
import Supplement.CentralCoordinates.Arrays

/-!
# Additive lines and the squares of a Suzuki root group

The central line has its intrinsic group description as the set
of squares. This gives its transport without choosing compatible
parameters on the two sides of a reflection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [Group G]
open Multiplicative

structure Line (F G : Type v) [Field F] [Group G] where
  axis : CentralCoordinates.Axis F G
  inj : Function.Injective (CentralCoordinates.root axis)

namespace Line
variable (L : Line F G)

def X := CentralCoordinates.root L.axis
def pos := L.axis.range

theorem mem (t : F) : L.X t ∈ L.pos := ⟨_,rfl⟩
theorem member {x : G} (h : x ∈ L.pos) : ∃ t, L.X t = x := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨y.toAdd,rfl⟩

@[simp] theorem zero : L.X 0 = 1 := map_one L.axis
theorem plus (t u : F) : L.X (t+u) = L.X t * L.X u := map_mul L.axis (ofAdd t) (ofAdd u)
theorem twice [CharP F 2] (t : F) : L.X t * L.X t = 1 := CentralCoordinates.binary L.axis t
theorem faithful : Function.Injective L.X := L.inj
theorem commute (t u : F) : Commute (L.X t) (L.X u) :=
  (Commute.all (ofAdd t) (ofAdd u)).map L.axis

def shiftBy (g : G) : Line F G where
  axis := (MulAut.conj g).toMonoidHom.comp L.axis
  inj := (MulAut.conj g).injective.comp L.inj

theorem at_shift (g : G) (t : F) :
    (L.shiftBy g).X t = MulAut.conj g (L.X t) := rfl

theorem shifted (g : G) : (L.shiftBy g).pos = move g L.pos := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact move_intro g (L.mem x.toAdd)
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact (L.shiftBy g).mem x.toAdd

end Line

def straight (A : Axis F G) : Line F G where
  axis := { toFun := fun t => A.X t.toAdd
            map_one' := A.zero
            map_mul' := fun x y => A.plus x.toAdd y.toAdd }
  inj := A.inj

variable [CharP F 2] {S : Suzuki.Twist F}

namespace Wing
variable (B : Wing S G)

def C : Line F G where
  axis :=
    { toFun := fun t => B.X (0,t.toAdd)
      map_one' := B.zero
      map_mul' := fun x y => by rw [B.plus]; simp [shift] }
  inj := fun _ _ h => congrArg Prod.snd (B.inj h)

theorem central (t : F) : B.C.X t = B.X (0,t) := rfl
theorem contained : B.C.pos ≤ B.pos := by
  rintro _ ⟨x,rfl⟩
  exact B.mem (0,x.toAdd)

theorem squares {x : G} (h : x ∈ B.pos) : x*x ∈ B.C.pos := by
  obtain ⟨p,rfl⟩ := B.member h
  rw [B.square]
  exact B.C.mem _

theorem is_square [Finite F] {x : G} (h : x ∈ B.C.pos) :
    ∃ y ∈ B.pos, y*y = x := by
  obtain ⟨t,rfl⟩ := B.C.member h
  obtain ⟨u,rfl⟩ := wt_onto S t
  exact ⟨_,B.mem (u,0),B.square _⟩

theorem in_line {x : G} (h : x ∈ B.pos) (e : x*x = 1) : x ∈ B.C.pos := by
  obtain ⟨⟨a,b⟩,rfl⟩ := B.member h
  rw [B.square,←B.zero] at e
  have z : wt S a = 0 := congrArg Prod.snd (B.inj e)
  have n : a = 0 := by simpa [wt] using z
  rw [n]
  exact B.C.mem b

end Wing

end QIso.Supplement.Octagon
