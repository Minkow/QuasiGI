import Supplement.Lattice.Form

/-!
# Reflections and products containing each index once

A vector fixed by a product of distinct simple reflections is
perpendicular to each of the corresponding simple roots.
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

def reflect (i : I) : Vector I →+ Vector I where
  toFun x := x - P.B (simple i) x • simple i
  map_zero' := by simp
  map_add' x y := by rw [map_add,add_smul]; abel

theorem reflect_def (i : I) (x : Vector I) :
    P.reflect i x = x - P.B (simple i) x • simple i := rfl

theorem reflect_pair (i : I) (x : Vector I) :
    P.B (simple i) (P.reflect i x) = -P.B (simple i) x := by
  rw [reflect_def,map_sub,map_zsmul,P.base,zsmul_eq_mul,Int.cast_id]
  ring

@[simp] theorem reflect_twice (i : I) (x : Vector I) : P.reflect i (P.reflect i x) = x := by
  rw [reflect_def,P.reflect_pair,reflect_def,neg_smul]; abel

theorem preserve (i : I) (x y : Vector I) :
    P.B (P.reflect i x) (P.reflect i y) = P.B x y := by
  rw [P.reflect_def i y,map_sub,map_zsmul,P.symm _ (simple i),P.reflect_pair,
    P.symm _ y,reflect_def,map_sub,map_zsmul,P.symm y (simple i),P.symm y x,
    zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id]
  ring

theorem reflect_root (i : I) {x : Vector I} (h : P.Root x) : P.Root (P.reflect i x) := by
  rwa [Root,preserve]

def word : List I → Vector I →+ Vector I
  | [] => AddMonoidHom.id _
  | i :: l => (P.reflect i).comp (word l)

@[simp] theorem word_nil (x : Vector I) : P.word [] x = x := rfl

theorem word_cons (i : I) (l : List I) (x : Vector I) :
    P.word (i::l) x = P.reflect i (P.word l x) := rfl

theorem word_append (l r : List I) (x : Vector I) :
    P.word (l ++ r) x = P.word l (P.word r x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,word_cons,ih,word_cons]

theorem word_injective (l : List I) : Function.Injective (P.word l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons i l ih => exact (Function.LeftInverse.injective (P.reflect_twice i)).comp ih

theorem word_root (l : List I) {x : Vector I} (h : P.Root x) : P.Root (P.word l x) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact P.reflect_root i ih

theorem word_coord {j : I} {l : List I} (h : j ∉ l) (x : Vector I) :
    P.word l x j = x j := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.mem_cons,not_or] at h
    rw [word_cons,reflect_def,Pi.sub_apply,Pi.smul_apply,simple_other h.1,smul_zero,
      sub_zero,ih h.2]

theorem word_orthogonal {l : List I} (d : l.Nodup) {x : Vector I}
    (h : P.word l x = x) : ∀ i ∈ l, P.B (simple i) x = 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at d
    have e := congrFun h i
    rw [word_cons,reflect_def,Pi.sub_apply,Pi.smul_apply,P.word_coord d.1,
      simple_self,zsmul_eq_mul,Int.cast_id,mul_one,sub_eq_self] at e
    rw [word_cons,reflect_def,e,zero_smul,sub_zero] at h
    rw [h] at e
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact e
    exact ih d.2 h _ hj

theorem word_fixed [Finite I] {l : List I} (d : l.Nodup) (a : ∀ i, i ∈ l)
    {x : Vector I} (h : P.word l x = x) : x = 0 :=
  P.radical fun i => P.word_orthogonal d h i (a i)

end Form

end QIso.Supplement.SimplyLaced
