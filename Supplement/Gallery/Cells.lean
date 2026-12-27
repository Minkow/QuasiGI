import Supplement.Gallery.Opposite

/-!
# Borel double cosets

Moving a reflection past a Borel factor leaves one positive
simple-root element. At an ascent this element can be absorbed
on the right. At a descent the rank-one Gauss identity supplies
the second cell.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

def cell (w : G) : Set G := {x | ∃ b ∈ D.B, ∃ c ∈ D.B, b*w*c = x}

omit [Finite G] in
theorem contains (w : G) : w ∈ D.cell w := ⟨1,D.B.one_mem,1,D.B.one_mem,by simp⟩

omit [Finite G] in
theorem absorb {x w : G} (h : x ∈ D.cell w) {a c : G} (l : a ∈ D.B) (r : c ∈ D.B) :
    a*x*c ∈ D.cell w := by
  obtain ⟨u,t,v,y,rfl⟩ := h
  exact ⟨_,D.B.mul_mem l t,_,D.B.mul_mem y r,by simp only [mul_assoc]⟩

omit [Finite G] in
theorem on_left {x w b : G} (l : b ∈ D.B) (h : x ∈ D.cell w) : b*x ∈ D.cell w :=
  by simpa using D.absorb h l D.B.one_mem

omit [Finite G] in
theorem on_right {x w b : G} (h : x ∈ D.cell w) (r : b ∈ D.B) : x*b ∈ D.cell w :=
  by simpa using D.absorb h D.B.one_mem r

omit [Finite G] in
theorem refold {w g : G} (h : g ∈ D.cell w) : D.cell g ⊆ D.cell w := by
  rintro _ ⟨u,t,v,z,rfl⟩
  exact D.absorb h t z

omit [Finite G] in
theorem transfer {g r : G} (e : r ∈ move g D.U) (x : G) : x*r*g ∈ D.cell (x*g) := by
  have l := D.on_right (D.contains (x*g)) (D.u_le (move_mem.mp e))
  simpa only [←mul_assoc,mul_inv_cancel_right] using l

theorem isolate (i : Bool) {b : G} (m : b ∈ D.B) :
    ∃ a ∈ D.B, ∃ r ∈ C.pos i, C.turn i * b = a * C.turn i * r := by
  obtain ⟨t,h,x,p,rfl⟩ := D.reverse_decomp m
  obtain ⟨v,_,r,u,rfl,k⟩ := D.strip i x p
  have q := (mem_normalizer_iff.mp (C.turn_normal i) t).mp h
  refine ⟨_,D.B.mul_mem (D.t_le q) (D.u_le k),r,u,?_⟩
  rw [MulAut.conj_apply]
  simp only [←mul_assoc,inv_mul_cancel_right]

omit [Finite G] in
theorem peel (i : Bool) {r : G} (p : r ∈ C.pos i) :
    r = 1 ∨ ∃ b ∈ D.B, ∃ y ∈ C.neg i, C.turn i * r = b*y := by
  cases i
  · obtain ⟨x,rfl⟩ := p
    by_cases n : x = 0
    · exact Or.inl (by rw [n,C.right.zero])
    exact Or.inr ⟨_,D.B.mul_mem (D.u_le (D.roots false (C.right.X_mem _)))
      (D.t_le (D.scales₂ _)),_,C.right.Y_mem _,C.right.gauss x n⟩
  obtain ⟨x,rfl⟩ := p
  by_cases n : x = 0
  · exact Or.inl (by rw [n,C.left.zero])
  exact Or.inr ⟨_,D.B.mul_mem (D.u_le (D.roots true (C.left.X_mem _)))
    (D.t_le (D.scales₁ _)),_,C.left.Y_mem _,C.left.gauss x n⟩

theorem cross {w x : G} (i : Bool) (m : x ∈ D.cell w)
    (side : C.pos i ≤ move w D.U ∨ C.neg i ≤ move w D.U) :
    C.turn i * x ∈ D.cell (C.turn i*w) ∪ D.cell w := by
  obtain ⟨b,k,c,l,rfl⟩ := m
  obtain ⟨a,p,r,d,e⟩ := D.isolate i k
  rw [←mul_assoc,←mul_assoc,e]
  rcases side with u|u
  · left
    rw [mul_assoc a,mul_assoc a]
    exact D.on_right (D.on_left p (D.transfer (u d) _)) l
  rcases D.peel i d with rfl|⟨t,h,z,j,s⟩
  · left
    rw [mul_one,mul_assoc a]
    exact D.absorb (D.contains _) p l
  right
  rw [mul_assoc a,s,mul_assoc a]
  exact D.on_right (D.on_left p (D.refold (D.on_left h (D.contains w)) (D.transfer (u j) t))) l

end Gallery

end QIso.Supplement.Hexagon
