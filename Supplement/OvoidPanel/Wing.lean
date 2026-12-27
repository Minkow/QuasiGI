import Supplement.OvoidPanel.Reversal

/-!
# The nonabelian end of an eight-step gallery

Both coordinates of a translation are retained. Reversal is
the involution of the permutation model.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Twist F}

structure Wing {F : Type v} [Field F] [CharP F 2] (S : Twist F)
    (G : Type v) [Group G] where
  j : Suzuki.group S →* G
  faithful : Function.Injective j

namespace Wing
variable (B : Wing S G)

def X (p : F × F) := B.j (S.chart.U p)
def s := B.j S.chart.W
def scale := B.j.comp S.chart.diagonal
def pos := S.chart.roots.map B.j
def neg := move B.s B.pos

theorem inj : Function.Injective B.X := B.faithful.comp S.chart.U_injective
@[simp] theorem zero : B.X 0 = 1 := by rw [X,U_zero,map_one]

theorem plus (p q : F × F) : B.X p * B.X q = B.X (shift S p q) := by
  rw [X,X,←map_mul,U_mul]
  rfl

theorem square (p : F × F) : B.X p * B.X p = B.X (0,wt S p.1) := by
  rw [X,←map_mul,U_square]
  rfl

theorem involution : B.s * B.s = 1 := by rw [s,←map_mul,swap_sq,map_one]

theorem diagonal (a : Fˣ) (p : F × F) :
    MulAut.conj (B.scale a) (B.X p) = B.X (stretch S a p) := by
  change B.j (S.chart.D a) * B.j (S.chart.U p) * (B.j (S.chart.D a))⁻¹ = _
  rw [←map_inv,←map_mul,←map_mul,D_move]
  rfl

theorem reverse (a : Fˣ) :
    MulAut.conj B.s (B.scale a) = B.scale a⁻¹ := by
  change B.j S.chart.W * B.j (S.chart.D a) * (B.j S.chart.W)⁻¹ = _
  rw [←map_mul,W_move,map_mul,mul_inv_cancel_right]
  rfl

theorem mem (p : F × F) : B.X p ∈ B.pos := ⟨_,⟨p,rfl⟩,rfl⟩

theorem member {x : G} (m : x ∈ B.pos) : ∃ p, B.X p = x := by
  obtain ⟨_,⟨p,rfl⟩,rfl⟩ := m
  exact ⟨p,rfl⟩

theorem size [Finite F] : Nat.card B.pos = Nat.card F ^ 2 := by
  rw [pos,Subgroup.card_map_of_injective B.faithful]
  have k := (action S).roots_order
  rw [Nat.card_prod,←sq] at k
  exact k

theorem gauss [Finite F] {x : G} (m : x ∈ B.pos) (n : x ≠ 1) :
    ∃ y ∈ B.pos, ∃ a, ∃ z ∈ B.neg, B.s * x = y * B.scale a * z := by
  obtain ⟨p,rfl⟩ := B.member m
  obtain ⟨q,a,r,d⟩ := affine_factor S.chart (Suzuki.pair S)
    (p := p) (by rintro rfl; exact n B.zero)
  refine ⟨_,B.mem q,a,_,move_intro B.s (B.mem r),?_⟩
  have h := congrArg B.j d
  simp only [MulAut.conj_apply,map_mul,map_inv] at h
  exact h

end Wing

end QIso.Supplement.Octagon
