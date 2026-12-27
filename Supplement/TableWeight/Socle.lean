import Supplement.TableWeight.Letters
import Supplement.JointWeight.Socle

/-!
# Combine the socle, outer and permutation contributions

For a nonalternating group the centralizer of a noncentral element
is nontrivial and proper, giving one extra bit over the least
index. Alternating groups use the partition into unequal blocks.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Diagonal Overlap Equiv Subgroup Finset Primitive
universe u
variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

def amount (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] :=
  factorWeight T + xi (Out T) + 2

theorem double_index (na : Nonabelian T) : leastIndex T * 2 ≤ Nat.card T := by
  obtain ⟨x,y,h⟩ := na
  let P := centralizer ({x} : Set T)
  have ne : P ≠ ⊤ := fun e => h (Eq.symm (mem_centralizer_singleton_iff.mp
    (show y ∈ P by rw [e]; exact mem_top _)))
  haveI : Nontrivial P := by
    have hx : x ∈ P := mem_centralizer_singleton_iff.mpr rfl
    refine ⟨⟨⟨x,hx⟩,1,fun e => h ?_⟩⟩
    rw [show x = 1 from congrArg Subtype.val e,one_mul,mul_one]
  exact (Nat.mul_le_mul (leastIndex_le ne)
    (show 2 ≤ Nat.card P from Finite.one_lt_card)).trans_eq P.index_mul_card

theorem extra_bit (na : Nonabelian T) : lg (leastIndex T) + 1 ≤ value T := by
  have order := double_index na
  have b := monotone (Nat.mul_pos (leastIndex_pos T) (by decide : 0 < 2)) order
  rw [lg_mul (leastIndex_pos T) (by decide),show lg 2 = 1 by simp [lg]] at b
  exact le_min b (by linarith [one_bit (leastIndex_two T)])

theorem pick (out : JointWeight.OuterMass.{u}) (na : Nonabelian T) :
    ∃ A : Pieces.{u,u} T, amount T ≤ 2 * A.price := by
  have pay := out T na
  by_cases alt : ∃ l, Alternating T l
  · obtain ⟨l,h⟩ := alt
    obtain ⟨A,ha⟩ := letters.{u} l h.1
    obtain ⟨e⟩ := h.2
    refine ⟨A.post e.symm.toMonoidHom e.symm.injective,?_⟩
    change amount T ≤ 2 * A.price
    rw [amount,factor_alt na h]
    rw [JointWeight.alternating_degree h] at pay
    linarith [letters_log h.1]
  let a : Piece.{u} := { T := T, nonab := na }
  refine ⟨Pieces.single a (MonoidHom.id T) Function.injective_id,?_⟩
  rw [Pieces.single_price,amount]
  have e : factorWeight T = lg (leastIndex T) := by
    rw [factorWeight,if_pos na,degreeCost,dif_neg alt]
    rfl
  rw [e]
  change lg (leastIndex T) + _ + 2 ≤ 2 * value T
  linarith [extra_bit na]

open Coordinate
variable {G : Type u} [Group G] [Finite G]

theorem socle_price (h : Reduced G) (perm : PermutationBound.{u} 2) :
    omegaSum G ≤ ∑ i : Coordinate (socle G), amount i.Factor := by
  have eq : omegaSum (toOuter G).ker = omegaSum (socle G) :=
    omegaWeight.congr (MulEquiv.ofBijective (toKernel G) h.kernel).symm
  have d : omegaSum (socle G) = ∑ i : Coordinate (socle G), factorWeight i.Factor := by
    rw [show omegaSum (socle G) = omegaSum ((i : Coordinate (socle G)) → i.Factor)
      from omegaWeight.congr h.product, omega_product]
    exact sum_congr rfl (fun _ _ => omega_simple)
  rw [image_cost (permAction G)]
  change omegaSum (Factors.stabilizer G) + _ ≤ _
  rw [image_cost (toOuter G),eq,d]
  unfold amount
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm _ (2 : ℝ)]
  exact add_le_add (add_le_add_left (JointWeight.outer G) _) (perm _ _)

end QIso.Supplement.TableWeight
