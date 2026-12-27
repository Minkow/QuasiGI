import Supplement.MinusSix.Simplex

/-!
# The four differences from any origin span

The Gram matrix is a nonzero multiple of the identity plus
the all-ones matrix. Its only possible obstruction is the
scalar five.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MinusSix
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w z u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

variable {p : I → V} {i j k : I}

theorem Simplex.cross (t : Simplex O p a) (r : Ordinary O)
    (n : i ≠ j) (m : k ≠ j) (o : i ≠ k) :
    O.B (p i-p j) (p k-p j) = a := by
  have b := r.sub (p i-p j) (p k-p j)
  rw [sub_sub_sub_cancel_right,t i k o,t i j n,t k j m] at b
  linear_combination b

abbrev Others := {i : I // i ≠ 0}

theorem four : Fintype.card Others = 4 := by
  rw [Fintype.card_subtype_compl (fun x : I => x = 0),Fintype.card_subtype_eq]
  change Fintype.card (ZMod 5) - 1 = 4
  rw [ZMod.card]

def star (p : I → V) (i : Others) := p i.val - p 0

theorem Simplex.dot (t : Simplex O p a) (r : Ordinary O)
    (g : Others → K) (i : Others) :
    O.B (star p i) (∑ j, g j • star p j) = ((∑ j, g j) + g i) * a := by
  change (O.B.right (star p i)) _ = _
  have e (j : Others) :
      O.B.right (star p i) (g j • star p j) =
        g j * a + if i = j then g j * a else 0 := by
    change O.B (star p i) (g j • star p j) = _
    rw [O.B.scale]
    by_cases n : i = j
    · subst j
      rw [if_pos rfl,r.mark,star,t _ _ i.property]
      ring
    rw [if_neg n,star,star,t.cross r i.property j.property (fun l => n (Subtype.ext l)),add_zero]
  rw [map_sum]
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ _),
    ←Finset.sum_mul,add_mul]

theorem Simplex.independent (t : Simplex O p a) (r : Ordinary O)
    (s : Small K) (n : a ≠ 0) : LinearIndependent K (star p) := by
  rw [Fintype.linearIndependent_iff]
  intro g b
  let x := ∑ j, g j
  have k (i : Others) : g i = -x := by
    have u := t.dot r g i
    rw [b,O.B.zero_right] at u
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp u.symm).resolve_right n)
  have u : x = 4 * -x := by
    calc
      x = ∑ _ : Others, -x := Finset.sum_congr rfl (fun i _ => k i)
      _ = 4 * -x := by rw [Finset.sum_const,Finset.card_univ,four,nsmul_eq_mul,Nat.cast_ofNat]
  have h : (5 : K)*x = 0 := by linear_combination u
  intro i
  rw [k,(mul_eq_zero.mp h).resolve_left s.five,neg_zero]

theorem Simplex.all (t : Simplex O p a) (r : Ordinary O) (s : Small K) (n : a ≠ 0)
    (d : finrank K V = 4) {U : Submodule K V}
    (m : ∀ i, p i-p 0 ∈ U) : ∀ x, x ∈ U := by
  haveI : Nonempty Others := ⟨⟨1,by decide⟩⟩
  have k : Submodule.span K (Set.range (star p)) ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact m _
  rw [(t.independent r s n).span_eq_top_of_card_eq_finrank (four.trans d.symm)] at k
  exact fun x => k (show x ∈ (⊤ : Submodule K V) from trivial)

end QIso.Supplement.MinusSix
