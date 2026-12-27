import Supplement.Lattice.Longest

/-!
# A count of the roots meeting a given root at inner product one

The squared inner products equal one on two opposite sets, four
at the chosen root and its negative, and zero elsewhere.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Form
variable (P : Form I)

variable [Fintype I]

def near (x : Vector I) := P.roots.filter fun y => P.B x y = 1

@[simp] theorem mem_near {x y : Vector I} :
    y ∈ P.near x ↔ P.Root y ∧ P.B x y = 1 := by rw [near,mem_filter,mem_roots]

theorem permute {M : Type*} [AddCommMonoid M] (l : List I) (f : Vector I → M) :
    ∑ x ∈ P.roots, f (P.word l x) = ∑ x ∈ P.roots, f x := by
  have h : ∀ x ∈ P.roots, P.word l x ∈ P.roots :=
    fun _ e => P.mem_roots.mpr (P.word_root l (P.mem_roots.mp e))
  have i := (P.word_injective l).injOn (s := (P.roots : Set (Vector I)))
  exact sum_nbij _ h i (surjOn_of_injOn_of_card_le _ h i le_rfl) fun _ _ => rfl

theorem sum_neg {M : Type*} [AddCommMonoid M] (f : Vector I → M) :
    ∑ x ∈ P.roots, f (-x) = ∑ x ∈ P.roots, f x := by
  have h : ∀ x ∈ P.roots, -x ∈ P.roots :=
    fun _ e => P.mem_roots.mpr (P.neg (P.mem_roots.mp e))
  have i : Set.InjOn (fun x => -x) (P.roots : Set (Vector I)) :=
    fun _ _ _ _ e => neg_injective e
  exact sum_nbij _ h i (surjOn_of_injOn_of_card_le _ h i le_rfl) fun _ _ => rfl

def contribution (x y : Vector I) : ℤ :=
  (if P.B x y = 1 then 1 else 0) + (if y = x then 4 else 0)

theorem two_signs {x y : Vector I} (e : P.Root x) (g : P.Root y) :
    P.B x y * P.B x y = P.contribution x y + P.contribution x (-y) := by
  by_cases b : y = x
  · subst y
    have m : -x ≠ x := by
      intro h
      have t := congrArg (P.B x) h
      rw [map_neg,show P.B x x = 2 from e] at t
      omega
    norm_num [contribution,m,show P.B x x = 2 from e]
  by_cases c : -y = x
  · subst x
    norm_num [contribution,b,show P.B y y = 2 from g]
  have h := P.strict e g (Ne.symm b)
  have k := P.strict e (P.neg g) (Ne.symm c)
  rw [map_neg] at k
  simp only [contribution,b,c,map_neg,if_false,add_zero]
  split_ifs with a d d
  · omega
  · rw [a]
    decide
  · rw [show P.B x y = -1 by omega]
    decide
  · rw [show P.B x y = 0 by omega]
    decide

theorem contribution_sum {x : Vector I} (e : P.Root x) :
    ∑ y ∈ P.roots, P.contribution x y = (P.near x).card + (4:ℤ) := by
  simp only [contribution,sum_add_distrib,←sum_filter]
  have b : P.roots.filter (fun y => y = x) = {x} := by ext; simp; rintro rfl; exact e
  rw [b,sum_singleton]
  simp [near]

theorem moment {x : Vector I} (e : P.Root x) :
    ∑ y ∈ P.roots, P.B x y * P.B x y = 2 * ((P.near x).card + (4:ℤ)) := by
  rw [sum_congr (s₂ := P.roots) rfl (fun _ h => P.two_signs e (P.mem_roots.mp h)),
    sum_add_distrib,P.sum_neg (P.contribution x),P.contribution_sum e,two_mul]

theorem near_word (l : List I) (x : Vector I) :
    (P.near (P.word l x)).card = (P.near x).card := by
  have e := P.permute l (fun y => if P.B (P.word l x) y = 1 then (1:ℕ) else 0)
  simp only [word_pair,←sum_filter,sum_const,smul_eq_mul,mul_one] at e
  exact e.symm

theorem root_count (o : P.Obtuse) : P.roots.card = 2 * P.positiveRoots.card := by
  let f : Vector I → ℕ := fun x => if 0 ≤ x then 1 else 0
  have k : ∀ x ∈ P.roots, 1 = f x + f (-x) := by
    intro x h
    have r := P.mem_roots.mp h
    rcases r.signs o with a|a
    · have b : ¬0 ≤ -x := fun e => a.exclusive ⟨P.neg r,e⟩
      simp only [f,if_pos a.2,if_neg b,add_zero]
    have b : ¬0 ≤ x := fun e => Pos.exclusive ⟨r,e⟩ a
    simp only [f,if_pos a.2,if_neg b,zero_add]
  have u : ∑ x ∈ P.roots, f x = P.positiveRoots.card := by
    simp only [f,←sum_filter,sum_const,smul_eq_mul,mul_one,positiveRoots]
  have e := sum_congr (s₂ := P.roots) rfl k
  rwa [sum_const,smul_eq_mul,mul_one,sum_add_distrib,P.sum_neg f,u,←two_mul] at e

end Form

end QIso.Supplement.SimplyLaced
