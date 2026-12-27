import Supplement.TableWeight.Width
import Supplement.TableWeight.Regular
import Supplement.TableWeight.Image
import Supplement.Primitive.Regular

/-!
# Permutation bounds from local conjugation images

A nonregular minimal normal subgroup contributes at most two times
the available degree minus two per simple factor. The action on
those factors has smaller degree, so induction pays the balance.
This argument does not use a primitive permutation order theorem.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Equiv Factors Subgroup Finset Overlap Primitive MulAction Soluble
universe u
variable {w : Weight.{u}} {G X T : Type u} [Group G] [Group T] [MulAction G X]
    {M : Subgroup G} [M.Normal] {q : M →* T} {x : X}

theorem shuffle_cost [Finite G] (r n : ℕ) (pos : 0 < r) (less : r < n) (a : G →* Perm (Fin r))
    (ih : Smaller w n) :
    w.total G ≤ w.total a.ker + 2*((r:ℝ)-1) := by
  letI : NeZero r := ⟨pos.ne'⟩
  let e : Fin r ≃ ULift.{u} (Fin r) := Equiv.ulift.symm
  let f := e.permCongrHom.toMonoidHom.comp a
  have eq : f.ker = a.ker := by
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    exact ⟨fun h => e.permCongrHom.injective (h.trans (map_one _).symm),
      fun h => by rw [show f g = e.permCongrHom (a g) from rfl,h,map_one]⟩
  have size : Fintype.card (ULift.{u} (Fin r)) = r := by simp
  have top := ih _ f.range (size.trans_lt less)
  rw [size] at top
  rw [w.image f,eq]
  exact add_le_add le_rfl top

theorem large_cost [Finite G] [Finite T] [IsSimpleGroup T] [IsPretransitive M X]
    (D : Rows q x) (use : PriceData w)
    (faith : Function.Injective (conjugate M)) (k : Function.Injective (toPermHom G X))
    (high : 7 ≤ Nat.card X) (ih : Smaller w (Nat.card X)) :
    w.total G ≤ 2*((Nat.card X:ℝ)-1) := by
  let d := max 7 (leastIndex T)
  have len : D.r * d ≤ Nat.card X := width D k high
  have less : D.r < Nat.card X := (lt_mul_of_one_lt_right D.pos
    (show 1 < d from lt_of_lt_of_le (by decide) (le_max_left _ _))).trans_le len
  have detect (g : D.shuffle.ker) (h : ∀ i ∈ univ, D.act i g = 1) : g = 1 := by
    apply D.detects faith
    funext i
    exact (h i (mem_univ i)).trans (map_one (D.act i)).symm
  have lower := (Weight.subdirect use.positive univ D.act detect).trans
    (sum_le_sum fun i _ => use.local_cost D.na (D.act i).range (D.inner_mem i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
  have m : (D.r:ℝ)*d ≤ Nat.card X := by exact_mod_cast len
  apply (shuffle_cost D.r _ D.pos less D.shuffle ih).trans
  change w.total D.shuffle.ker ≤ (D.r:ℝ)*(2*((d:ℝ)-1)) at lower
  linarith

theorem order_or_nonregular [Finite G] [Finite X] [Nontrivial G] [Nontrivial X]
    (prim : IsPreprimitive G X) (k : Function.Injective (toPermHom G X)) :
    bits G ≤ 2*((Nat.card X:ℝ)-1) ∨
    ∃ M : Subgroup G, Socle.Atom M ∧ 7 ≤ Nat.card X ∧ Nat.card X < Nat.card M := by
  by_cases high : 7 ≤ Nat.card X
  · obtain ⟨M,_,atom⟩ := Socle.atom_inside (G := G) (A := ⊤) inferInstance top_ne_bot
    letI := atom.normal
    haveI := Primitive.transitive k prim atom.nonzero
    by_cases reg : Nat.card M ≤ Nat.card X
    · have order : Nat.card G ≤ Nat.card X ^ (1 + Nat.log 2 (Nat.card X)) := by
        rw [←(conjugate M).ker.card_mul_index,index_ker,pow_add,pow_one]
        apply Nat.mul_le_mul (Primitive.centralizer k (M := M) central_comm)
        exact (aut_rough M (conjugate M).range).trans
          ((Nat.pow_le_pow_left reg _).trans
            (Nat.pow_le_pow_right Nat.card_pos (Nat.log_mono_right reg)))
      exact .inl ((monotone Nat.card_pos order).trans (regular_cost high))
    exact .inr ⟨M,atom,high,lt_of_not_ge reg⟩
  left
  have d := Nat.card_le_card_of_injective _ k
  rw [Nat.card_perm] at d
  have lo : 2 ≤ Nat.card X := Finite.one_lt_card
  have h := bits_of_four (d.trans (tiny lo (by omega)))
  rwa [Nat.cast_sub (show 1 ≤ Nat.card X by omega), Nat.cast_one] at h

theorem primitive_cost [Finite G] [Finite X] [Nontrivial G] [Nontrivial X]
    (use : PriceData w) (prim : IsPreprimitive G X)
    (k : Function.Injective (toPermHom G X)) (ih : Smaller w (Nat.card X)) :
    w.total G ≤ 2*((Nat.card X:ℝ)-1) := by
  rcases order_or_nonregular prim k with bound|⟨M,atom,high,big⟩
  · exact (use.bits G).trans bound
  letI := atom.normal
  haveI := Primitive.transitive k prim atom.nonzero
  have faithful := faithful_conjugation k prim big
  obtain ⟨T,_,_,q,h,b⟩ := simple_factor atom (nonabelian k big)
  letI : Finite T := Finite.of_surjective _ h
  let x := Classical.arbitrary X
  obtain ⟨D⟩ := rows x atom h b
  exact large_cost D use faithful k high ih

theorem PriceData.priced (use : PriceData w) : Priced w := by
  apply close use.positive
  intro α _ _ J _ prim ih
  haveI : Nontrivial α := by
    by_contra! s
    exact (not_subsingleton J) inferInstance
  rw [←Nat.card_eq_fintype_card] at ih ⊢
  exact primitive_cost use prim J.subtype_injective ih

theorem outer_costs (out : JointWeight.OuterOrder.{u}) : Costs.{u} :=
  fun u => (full_price u out).priced

theorem bare_costs (out : JointWeight.OuterMass.{u}) :
    Priced omegaWeight.{u} ∧ Priced weight.{u} :=
  ⟨(bare_price (.inl rfl) out).priced,(bare_price (.inr rfl) out).priced⟩

end QIso.Supplement.TableWeight
