import Supplement.Split.Bracket
import Supplement.Fork.Cartan

/-!
# The action of a coroot on the simple pairs

Weights are recorded by lattice vectors. Conjugating by a simple
reflection reflects the vector. The same holds for its inverse,
since the square is diagonal.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

def Acts (v : Vector I) (a : Kˣ) (g : G) : Prop :=
  ∀ i, Weight (D.R i) g (a ^ (P.B (simple i) v))

variable {D} {x y : Vector I} {a : Kˣ} {g h : G}

namespace Acts

theorem mul (p : D.Acts x a g) (q : D.Acts y a h) : D.Acts (x+y) a (g*h) := by
  intro i
  rw [map_add,zpow_add]
  constructor
  · intro t
    rw [map_mul,MulAut.mul_apply,(q i).pos,(p i).pos,Units.val_mul,mul_assoc]
  intro t
  rw [map_mul,MulAut.mul_apply,(q i).neg,(p i).neg,mul_inv_rev,Units.val_mul,mul_assoc,mul_left_comm]

theorem central (p : D.Acts x a g) (i : I) (b : Kˣ) :
    MulAut.conj g ((D.R i).scale b) = (D.R i).scale b := (p i).central b

variable [Fintype I] [Finite K] (C : D.roots.Cartan)
include C

theorem basic (i : I) (a : Kˣ) : D.Acts (simple i) a ((D.R i).scale a) :=
  fun j => C.action j i a

theorem scaled (i : I) (k : ℤ) (a : Kˣ) :
    D.Acts (k • simple i) a ((D.R i).scale (a^k)) := by
  intro j
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id,zpow_mul]
  exact C.action j i (a^k)

theorem through (p : D.Acts x a g) (i : I) :
    D.Acts (P.reflect i x) a (MulAut.conj (D.R i).s g) := by
  rw [(p i).through,←zpow_neg,Form.reflect_def,sub_eq_neg_add,←neg_smul]
  exact mul (scaled C _ _ _) p

theorem back (p : D.Acts x a g) (i : I) :
    D.Acts (P.reflect i x) a (MulAut.conj (D.R i).s⁻¹ g) := by
  have h := p.central i (-1)
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul,←Axis.s_square] at h
  have t : MulAut.conj (D.R i).s⁻¹ g = MulAut.conj (D.R i).s g := by
    rw [MulAut.conj_apply,MulAut.conj_apply,inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul,
      ←mul_assoc _ _ (D.R i).s⁻¹,eq_mul_inv_iff_mul_eq]
    simpa [mul_assoc] using h
  rw [t]
  exact p.through C i

theorem rotate (p : D.Acts x a g) (l : List I) :
    D.Acts (P.word l x) a (MulAut.conj (D.n l) g) := by
  induction l with
  | nil => simpa [n] using p
  | cons i l ih =>
    rw [show D.n (i::l) = (D.R i).s * D.n l from rfl,map_mul,MulAut.mul_apply]
    exact ih.through C i

theorem unrotate (p : D.Acts x a g) (l : List I) :
    D.Acts (P.word l.reverse x) a (MulAut.conj (D.n l)⁻¹ g) := by
  induction l generalizing g x with
  | nil => simpa [n] using p
  | cons i l ih =>
    rw [show D.n (i::l) = (D.R i).s * D.n l from rfl,mul_inv_rev,map_mul,MulAut.mul_apply,
      List.reverse_cons,Form.word_append]
    exact ih (p.back C i)

theorem realize (e : P.Root x) (a : Kˣ) : ∃ g, D.Acts x a g := by
  obtain ⟨l,i,rfl⟩ := e.orbit D.obtuse
  exact ⟨_,(basic C i a).rotate C l⟩

end Acts

end LocalData

end QIso.Supplement.SimplyLaced
