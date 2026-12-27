import Supplement.RootSystem.Scalars

/-!
# Deleting two turns at the first sign change

Pull an ordered pair back through a word until its simple
reflection occurs. The first such occurrence can be transported
to the front. Only the ordered groups, and not their chosen
field coordinates, need to be transported.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

def word (P : Frame I K G) (l : List I) := (l.map fun i => (P.axis i).s).prod

@[simp] theorem empty : word P [] = 1 := rfl

theorem cons (i : I) (l : List I) : word P (i::l) = (P.axis i).s * word P l := rfl

theorem append (t l : List I) : word P (t++l) = word P t * word P l := by
  rw [word,List.map_append,List.prod_append]
  rfl

namespace Chart
variable (D : Chart P R)

theorem pull (l : List I) (r : R) :
    (∃ y, move (word P l) (D.A y) = D.A r ∧ move (word P l) (D.Z y) = D.Z r) ∨
    ∃ w j v, l = w ++ j :: v ∧ move (word P w) (P.pos j) = D.A r ∧
      move (word P w) (P.neg j) = D.Z r := by
  induction l generalizing r with
  | nil => exact Or.inl ⟨r,move_one _,move_one _⟩
  | cons i l ih =>
    by_cases h : r = D.base i
    · subst r
      exact Or.inr ⟨[],i,l,rfl,(move_one _).trans (D.plus _).symm,
        (move_one _).trans (D.minus _).symm⟩
    obtain ⟨x,_,a,b⟩ := D.across h
    rcases ih x with ⟨y,c,d⟩|⟨w,j,v,rfl,c,d⟩
    · exact Or.inl ⟨y,by rw [cons,move_mul,c,a],by rw [cons,move_mul,d,b]⟩
    exact Or.inr ⟨i::w,j,v,rfl,by rw [cons,move_mul,c,a],by rw [cons,move_mul,d,b]⟩

include D
theorem cancel (i j : I) (w : List I) (a : move (word P w) (P.pos j) = P.pos i)
    (b : move (word P w) (P.neg j) = P.neg i) :
    ∃ t ∈ torus P, (P.axis i).s * (word P w * (P.axis j).s) = t * word P w := by
  obtain ⟨u,h⟩ := Pin.transported_between (P.axis j) (P.axis i) a b
  have e : (P.axis i).s * Pin.turn (P.axis i) u ∈ torus P := by
    have k := (torus P).mul_mem (D.conjugate i (D.scale i u)) (D.scale i (-1))
    rw [MulAut.conj_apply,←Axis.s_square,mul_assoc,inv_mul_cancel_left,mul_assoc] at k
    exact k
  exact ⟨_,e,by rw [h,mul_assoc]⟩

theorem shorten (i : I) (l : List I) :
    (∃ y, move (word P (i::l)) (D.A y) = P.neg i) ∨
    ∃ k : List I, k.length < (i::l).length ∧
      ∃ t ∈ torus P, word P (i::l) = t * word P k := by
  rcases D.pull l (D.base i) with ⟨y,a,_⟩|⟨w,j,v,rfl,a,b⟩
  · refine Or.inl ⟨y,?_⟩
    rw [cons,move_mul,a,D.plus]
    exact (P.axis i).swapped
  obtain ⟨t,m,e⟩ := D.cancel i j w (a.trans (D.plus i)) (b.trans (D.minus i))
  refine Or.inr ⟨w++v,by simp only [List.length_append,List.length_cons]; omega,t,m,?_⟩
  rw [cons,append,cons,←mul_assoc (word P w),←mul_assoc,e,mul_assoc,append]

end Chart

end QIso.Supplement.RootSystem
