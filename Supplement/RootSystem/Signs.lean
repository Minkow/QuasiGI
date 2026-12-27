import Supplement.RootSystem.Descent

/-!
# The signed action on pairs

Each word has an underlying permutation of the pairs. The
choice of a sign at each target index determines its image
of the positive group, regardless of that permutation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

namespace Chart
variable (D : Chart P R)

def paired (g : G) (x y : R) : Prop :=
  (move g (D.A x) = D.A y ∧ move g (D.Z x) = D.Z y) ∨
  (move g (D.A x) = D.Z y ∧ move g (D.Z x) = D.A y)

theorem follows {g h : G} {x y z : R} (a : D.paired g y z) (b : D.paired h x y) :
    D.paired (g*h) x z := by
  unfold paired
  rw [move_mul,move_mul]
  rcases b with ⟨e,f⟩|⟨e,f⟩
  · rw [e,f]
    exact a
  rw [e,f]
  rcases a with ⟨r,s⟩|⟨r,s⟩
  · exact Or.inr ⟨s,r⟩
  exact Or.inl ⟨s,r⟩

theorem simple (i : I) (x : R) : D.paired (P.axis i).s x (D.step i x) := by
  by_cases a : x = D.base i
  · subst x
    rw [D.pivot]
    right
    rw [D.plus,D.minus]
    exact ⟨(P.axis i).swapped,StringLaw.swap_back _⟩
  exact Or.inl ⟨D.upper i x a,D.lower i x a⟩

theorem permutes (l : List I) :
    ∃ π : Equiv.Perm R, ∀ x, D.paired (word P l) x (π x) := by
  induction l with
  | nil => exact ⟨1,fun _ => Or.inl ⟨move_one _,move_one _⟩⟩
  | cons i l ih =>
    obtain ⟨π,h⟩ := ih
    exact ⟨D.step i * π,fun x => D.follows (D.simple i _) (h x)⟩

variable [Fintype R]

theorem either_side (l : List I) (i : I) :
    move (word P l) (P.axis i).pos ≤ D.U ∨ move (word P l) (P.axis i).negRoot ≤ D.U := by
  obtain ⟨π,a⟩ := D.permutes l
  have e := a (D.base i)
  unfold paired at e
  rw [D.plus,D.minus] at e
  exact e.imp (fun h => h.1.le.trans (D.root _)) (fun h => h.2.le.trans (D.root _))

omit [Fintype R] in
def region (b : R → Bool) : Subgroup G := ⨆ x, if b x then D.A x else D.Z x

theorem encode (l : List I) : ∃ b, move (word P l) D.U = D.region b := by
  obtain ⟨π,h⟩ := D.permutes l
  let b : R → Bool := fun y => decide (move (word P l) (D.A (π.symm y)) = D.A y)
  have e (x : R) :
      move (word P l) (D.A x) = if b (π x) then D.A (π x) else D.Z (π x) := by
    simp only [b,Equiv.symm_apply_apply,decide_eq_true_eq]
    split
    · assumption
    next v => exact ((h x).resolve_left (fun r => v r.1)).1
  refine ⟨b,le_antisymm (D.move_block _ ?_) (iSup_le ?_)⟩
  · intro x _
    exact le_iSup_of_le (π x) (e x).le
  intro y
  obtain ⟨x,rfl⟩ := π.surjective y
  rw [←e]
  exact move_le _ (D.root x)

end Chart

end QIso.Supplement.RootSystem
