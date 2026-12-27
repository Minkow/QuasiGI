import Supplement.ExactLift.Lines
import Supplement.ExactLift.Fibre
import Supplement.Realization.Conclusion

/-!
# Unique lift of a prescribed projective matching

The two faithful additive actions can be compared on the full
fibre product. The lift is unique even though the intertwiner
is not. No assumption about a simultaneous lift is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ExactLift
open Subgroup Module Submodule Twins Moving
universe u v w i j

variable {A : Type u} [Group A] {B : Type v} [Group B]
  {X : Type i} [AddCommGroup X] {Y : Type j} [AddCommGroup Y]
  {ρ : A →* AddAut X} {σ : B →* AddAut Y}
  {α : (A ⧸ center A) ≃* (B ⧸ center B)}

def Intertwines (ρ : A →* AddAut X) (σ : B →* AddAut Y) (β : A ≃* B) : Prop :=
  ∃ e : X ≃+ Y, ∀ a x, e (ρ a x) = σ (β a) (e x)

theorem exact_of_projective (p : Quasi A) (q : Quasi B)
    (i : Function.Injective ρ) (j : Function.Injective σ) (c : Twins.commutative σ)
    (m : Projective ρ σ α) : ∃ β : A ≃* B, Pair.Lifts α β ∧ Intertwines ρ σ β := by
  have d : Projective ρ σ ((pair α).graph p q (proper α q)) := by rw [graph]; exact m
  obtain ⟨e,h⟩ := Projective.onCore (pair α) (core α p q) p q (proper α q) d c
  obtain ⟨β,l,r⟩ := (core α p q).descent ρ σ i j e h p q (proper α q)
  change Pair.Lifts ((pair α).graph p q (proper α q)) β at l
  rw [graph] at l
  exact ⟨β,l,e,r⟩

open Tensor Tensor.Problem Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {R : Subgroup Q.Marginal} {S : Subgroup Q.flip.Marginal}

theorem natural (r : Large R) (s : Large S)
    (α : (R ⧸ center R) ≃* (S ⧸ center S)) :
    ∃ β : R ≃* S, Pair.Lifts α β ∧
      (∀ β' : R ≃* S, Pair.Lifts α β' → β' = β) ∧
      (Intertwines (action R) (action S) β ∨
        Intertwines (dualAction p (action R)) (action S) β) := by
  obtain ⟨M⟩ := matrix_image r
  obtain ⟨N⟩ := matrix_image s
  have c := commutative N
  rcases projective_law p Q R S r s α with h|h
  · obtain ⟨β,u,k⟩ := exact_of_projective r.quasi s.quasi M.injective N.injective c h
    exact ⟨β,u,fun _ e => unique α e u r.quasi s.quasi,Or.inl k⟩
  obtain ⟨β,u,k⟩ := exact_of_projective r.quasi s.quasi
    (dual_injective p _ M.injective) N.injective c h
  exact ⟨β,u,fun _ e => unique α e u r.quasi s.quasi,Or.inr k⟩

end QIso.Supplement.ExactLift
