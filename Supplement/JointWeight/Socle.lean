import Supplement.JointWeight.Blocks

/-!
# Combining the contributions above a radical-free socle

Use restrictions of the simple-coordinate action for the outer
term. We only use the section bound for Xi, never monotonicity
of Omega on arbitrary subgroups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

variable {G I : Type u} [Group G] [Finite G]
  {T : I → Type u} [∀ i, Group (T i)] [∀ i, Finite (T i)]

theorem coordinates (S : Finset I) (f : ∀ i, G →* T i)
    (sep : ∀ x : G, (∀ i ∈ S, f i x = 1) → x = 1) :
    xi G ≤ ∑ i ∈ S, xi (T i) := by
  induction S using Finset.induction_on generalizing G with
  | empty =>
    haveI : Subsingleton G := ⟨fun _ _ =>
      (sep _ (by simp)).trans (sep _ (by simp)).symm⟩
    rw [sum_empty,xi_abelian (fun _ _ => Subsingleton.elim _ _)]
  | @insert i S hi ih =>
    have b : xi (f i).ker ≤ ∑ j ∈ S, xi (T j) := by
      apply ih (fun j => (f j).comp (f i).ker.subtype)
      intro x e
      apply Subtype.ext
      apply sep
      intro j hj
      rcases mem_insert.mp hj with rfl|m
      · exact x.property
      exact e _ m
    rw [sum_insert hi,add_comm (xi (T i))]
    exact (xi_le_extension (f i)).trans (add_le_add_right b _)

open Coordinate

theorem outer (G : Type u) [Group G] [Finite G] :
    omegaSum (toOuter G).range ≤ ∑ i : Coordinate (socle G), xi (Out i.Factor) := by
  refine (omega_le_xi _).trans ?_
  apply coordinates univ (fun i => (Pi.evalMonoidHom (fun j : Coordinate (socle G) =>
    Out j.Factor) i).comp (toOuter G).range.subtype)
  intro x e
  exact Subtype.ext (funext fun i => e i (mem_univ i))

theorem socle_charge (h : Reduced G) (perm : PermutationBound.{u} 4) :
    omegaSum G ≤ ∑ i : Coordinate (socle G), charge i.Factor := by
  have eq : omegaSum (toOuter G).ker = omegaSum (socle G) :=
    omegaWeight.congr (MulEquiv.ofBijective (toKernel G) h.kernel).symm
  have d : omegaSum (socle G) = ∑ i : Coordinate (socle G), factorWeight i.Factor := by
    rw [show omegaSum (socle G) = omegaSum ((i : Coordinate (socle G)) → i.Factor)
      from omegaWeight.congr h.product, omega_product]
    exact sum_congr rfl (fun _ _ => omega_simple)
  rw [image_cost (permAction G)]
  change omegaSum (Factors.stabilizer G) + _ ≤ _
  rw [image_cost (toOuter G),eq,d]
  unfold charge
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm _ (4 : ℝ)]
  exact add_le_add (add_le_add_left (outer G) _) (perm _ _)

end QIso.Supplement.JointWeight
