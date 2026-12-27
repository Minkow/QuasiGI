import Supplement.Unital.Support
import Supplement.Index.Least

/-!
# A test for permutation degree using one conjugacy class

Only one central parameter must survive the homomorphism.
The conjugators in the ambient group need not normalize the source
or the image of its distinguished central subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Subgroup MulAction Index
universe v w
variable {G U : Type v} [Group G] [Group U] {X : Type w}

open Equiv Overlap

def Line (G : Type v) [Group G] (d : ℕ) : Prop :=
  ∃ (A : Type v) (_ : Group A) (_ : Finite A) (ι : A →* G)
    (C R : Subgroup A) (u : C) (r : ℕ), Unital.Pairing C R ∧
      Nat.card R * r^2 ≤ Nat.card A ∧ d ≤ Nat.card C * r ∧ ι u.val ≠ 1 ∧
      ∀ z : C, z ≠ 1 → ∃ g : G, g * ι u.val = ι z.val * g

variable {d : ℕ}

theorem Line.transport (h : Line G d) (e : G ≃* U) : Line U d := by
  obtain ⟨A,b,c,ι,C,R,u,r,p,k,l,n,t⟩ := h
  refine ⟨A,b,c,e.toMonoidHom.comp ι,C,R,u,r,p,k,l,?_,?_⟩
  · exact fun h => n (e.injective (h.trans (map_one e).symm))
  intro z a
  obtain ⟨g,m⟩ := t z a
  exact ⟨e g,(map_mul e _ _).symm.trans ((congrArg e m).trans (map_mul e _ _))⟩

theorem Line.degree [Finite X] (h : Line G d) (ρ : G →* Perm X) (i : Function.Injective ρ) :
    d ≤ Nat.card X := by
  obtain ⟨A,_,_,ι,C,R,u,r,p,k,l,n,t⟩ := h
  letI := MulAction.compHom X (ρ.comp ι)
  have mv : ∃ x : X, u • x ≠ x := by
    by_contra! a
    exact n (i ((show ρ (ι u.val) = 1 from Equiv.ext a).trans (map_one ρ).symm))
  obtain ⟨x,b⟩ := mv
  apply l.trans
  apply p.degree k b
  intro z m
  obtain ⟨g,v⟩ := t z m
  refine ⟨ρ g,fun y => ?_⟩
  have e := congrArg ρ v
  rw [map_mul,map_mul] at e
  exact Equiv.congr_fun e y

theorem Line.minimum [Finite G] [IsSimpleGroup G] (h : Line G d) : d ≤ leastIndex G := by
  obtain ⟨Y,_,ρ,i,s⟩ := Index.least G
  exact (h.degree ρ i).trans_eq s

end QIso.Supplement.Fusion
