import Supplement.Fork.Roots
import Supplement.Fork.Scale

/-!
# Transport of simple coroots along the stem

Only the weights of a diagonal element on the other simple pairs
are supplied. The weight on its own pair, the commutation of
diagonal elements and their transport by reflections are derived.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace Roots
variable (D : Roots P K G)

def Cartan : Prop :=
  ∀ i j, i ≠ j → ∀ a : Kˣ,
    Weight (D.R i) ((D.R j).scale a) (a ^ (P.B (simple i) (simple j)))

variable {D} (C : D.Cartan)
namespace Cartan
include C

theorem action (i j : I) (a : Kˣ) :
    Weight (D.R i) ((D.R j).scale a) (a ^ (P.B (simple i) (simple j))) := by
  by_cases d : i = j
  · subst j
    rw [P.base]
    exact_mod_cast Weight.diagonal (D.R i) a
  exact C i j d a

theorem central (i j : I) (a b : Kˣ) :
    MulAut.conj ((D.R j).scale a) ((D.R i).scale b) = (D.R i).scale b :=
  (C.action i j a).central b

theorem commute (i j : I) (a b : Kˣ) :
    (D.R j).scale a * (D.R i).scale b = (D.R i).scale b * (D.R j).scale a := by
  have h := C.central i j a b
  rwa [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at h

theorem reverse (i : I) (a : Kˣ) :
    MulAut.conj (D.R i).s ((D.R i).scale a) = ((D.R i).scale a)⁻¹ := by
  have h := (C.action i i a).through
  rw [P.base,Weight.scale_inv,show a ^ (2:ℤ) = a*a by rw [zpow_two],
    Weight.scale_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at h
  exact h

theorem across {i j : I} (e : P.B (simple i) (simple j) = -1) (a : Kˣ) :
    MulAut.conj (D.R i).s ((D.R j).scale a) = (D.R i).scale a * (D.R j).scale a := by
  have h := (C.action i j a).through
  rwa [e,zpow_neg_one,inv_inv] at h

theorem fixed {i : I} {l : List I} (h : ∀ k ∈ l, P.B (simple k) (simple i) = 0)
    (a : Kˣ) : MulAut.conj (D.n l) ((D.R i).scale a) = (D.R i).scale a := by
  induction l with
  | nil => simp [n]
  | cons k l ih =>
    have e := (C.action k i a).through
    rw [h k List.mem_cons_self,zpow_zero,inv_one,Weight.scale_one,one_mul] at e
    rw [D.n_cons,map_mul,MulAut.mul_apply,ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)),e]

theorem advance {l : List I} {i j : I} (h : P.Step l i j) (a : Kˣ) :
    MulAut.conj (D.n l) ((D.R i).scale a) = (D.R j).scale a := by
  obtain ⟨u,v,rfl,e,g,k⟩ := h
  have b := (P.symm (simple j) (simple i)).trans e
  rw [D.n_append,D.n_cons,D.n_cons,map_mul,MulAut.mul_apply,map_mul,MulAut.mul_apply,
    map_mul,MulAut.mul_apply,C.fixed g,C.across b,C.commute i j,map_mul,
    C.reverse,C.across e,inv_mul_cancel_left,C.fixed k]

end Cartan

end Roots

end QIso.Supplement.SimplyLaced
