import Supplement.MixedPair.Regular

/-!
# Four simultaneous diagonal weights

All diagonal products will be handled through their eight
root actions. These conditions are stable under multiplication
even before commutation of the diagonals is known.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

theorem combine {R : Axis F G} {g h : G} {a b : Fˣ}
    (m : Weight R g a) (n : Weight R h b) : Weight R (g*h) (a*b) := by
  constructor
  · intro x
    rw [map_mul,MulAut.mul_apply,n.pos,m.pos,Units.val_mul,mul_assoc]
  intro x
  rw [map_mul,MulAut.mul_apply,n.neg,m.neg,mul_inv_rev,Units.val_mul,mul_comm (↑b⁻¹ : F) (↑a⁻¹ : F),
    mul_assoc]

namespace Axes
variable (S : Axes F K G)

structure Labels (g : G) (a b : Fˣ) (c d : Kˣ) : Prop where
  one : Weight S.A g a
  two : Weight S.B g b
  three : Weight S.C g c
  four : Weight S.D g d

def Diagonal (g : G) : Prop := ∃ a b c d, S.Labels g a b c d

def Central (t : G) : Prop := ∀ g, S.Diagonal g → Commute g t

variable {S} {g h : G} {a b r s : Fˣ} {c d u v : Kˣ}

theorem Labels.mul (m : S.Labels g a b c d) (n : S.Labels h r s u v) :
    S.Labels (g*h) (a*r) (b*s) (c*u) (d*v) :=
  ⟨combine m.one n.one,combine m.two n.two,combine m.three n.three,combine m.four n.four⟩

theorem Labels.diagonal (l : S.Labels g a b c d) : S.Diagonal g := ⟨_,_,_,_,l⟩

theorem Diagonal.mul (m : S.Diagonal g) (n : S.Diagonal h) : S.Diagonal (g*h) := by
  obtain ⟨a,b,c,d,l⟩ := m
  obtain ⟨r,s,u,v,k⟩ := n
  exact (l.mul k).diagonal

theorem Central.mul (m : S.Central g) (n : S.Central h) : S.Central (g*h) :=
  fun _ l => (m _ l).mul_right (n _ l)

theorem center {R : Axis F G} {a : Fˣ} (w : Weight R g a) (b : Fˣ) :
    Commute g (R.scale b) := mul_inv_eq_iff_eq_mul.mp (w.central b)

theorem centralA (S : Axes F K G) (a : Fˣ) : S.Central (S.A.scale a) := by
  rintro g ⟨_,_,_,_,l⟩
  exact center l.one a

theorem centralB (S : Axes F K G) (a : Fˣ) : S.Central (S.B.scale a) := by
  rintro g ⟨_,_,_,_,l⟩
  exact center l.two a

theorem centralC (S : Axes F K G) (a : Kˣ) : S.Central (S.C.scale a) := by
  rintro g ⟨_,_,_,_,l⟩
  exact center l.three a

theorem centralD (S : Axes F K G) (a : Kˣ) : S.Central (S.D.scale a) := by
  rintro g ⟨_,_,_,_,l⟩
  exact center l.four a

end Axes

end QIso.Supplement.MixedPair
