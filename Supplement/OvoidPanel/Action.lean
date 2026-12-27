import Supplement.OvoidPanel.Wing
import Supplement.OvoidPanel.Span

/-!
# Determination by the two signs

On a Suzuki wing a conjugation agreeing with one diagonal
on translations and their opposites agrees on the whole image.
The action on reversal therefore follows from the signed weights.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Twist F}

namespace Wing
variable (B : Wing S G)

theorem image : move B.s B.pos = (move S.chart.W S.chart.roots).map B.j := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,m,rfl⟩,rfl⟩
    refine ⟨_,move_intro S.chart.W m,?_⟩
    rw [map_mul,map_mul,map_inv]
    rfl
  rintro _ ⟨_,⟨x,m,rfl⟩,rfl⟩
  refine ⟨_,mem_map_of_mem _ m,?_⟩
  change MulAut.conj (B.j S.chart.W) (B.j x) = B.j (MulAut.conj S.chart.W x)
  rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]

variable [Finite F]

theorem span : B.pos ⊔ B.neg = B.j.range := by
  letI := Suzuki.simple S
  rw [neg,B.image,pos,←Subgroup.map_sup,both_generate S.chart (Suzuki.pair S)]
  apply SetLike.ext
  intro y
  constructor
  · rintro ⟨x,_,e⟩
    exact ⟨x,e⟩
  rintro ⟨x,e⟩
  exact ⟨x,mem_top _,e⟩

structure Weight (g : G) (a : Fˣ) : Prop where
  pos : ∀ p, MulAut.conj g (B.X p) = B.X (stretch S a p)
  neg : ∀ p, MulAut.conj g (MulAut.conj B.s (B.X p)) =
    MulAut.conj B.s (B.X (stretch S (↑a⁻¹) p))

omit [Finite F] in
theorem weights (a : Fˣ) : B.Weight (B.scale a) a where
  pos := B.diagonal a
  neg p := by
    have e := B.reverse a⁻¹
    rw [inv_inv,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at e
    rw [←MulAut.mul_apply,←map_mul,←e,map_mul,MulAut.mul_apply,B.diagonal]

variable {B} {g : G} {a : Fˣ} (h : B.Weight g a)
include h

theorem Weight.agree {x : G} (m : x ∈ B.j.range) :
    MulAut.conj g x = MulAut.conj (B.scale a) x := by
  let H := MonoidHom.eqLocus (MulAut.conj g).toMonoidHom (MulAut.conj (B.scale a)).toMonoidHom
  have v : B.j.range ≤ H := by
    rw [←B.span]
    apply sup_le
    · intro y t
      obtain ⟨p,rfl⟩ := B.member t
      exact (h.pos p).trans (B.diagonal a p).symm
    rintro _ ⟨y,t,rfl⟩
    obtain ⟨p,rfl⟩ := B.member t
    exact (h.neg p).trans ((B.weights a).neg p).symm
  exact v m

theorem Weight.identity (u : a = 1) {x : G} (m : x ∈ B.j.range) : Commute g x := by
  have e := h.agree m
  rw [u,map_one,map_one,MulAut.one_apply,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at e
  exact e

theorem Weight.through :
    MulAut.conj B.s g = B.scale a⁻¹ * (B.scale a)⁻¹ * g := by
  have e := h.agree (x := B.s) ⟨_,rfl⟩
  have j : Commute ((B.scale a)⁻¹ * g) B.s := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [←MulAut.conj_apply,map_mul,MulAut.mul_apply,e,←MulAut.mul_apply,←map_mul,
      inv_mul_cancel,map_one,MulAut.one_apply]
  have d : g = B.scale a * ((B.scale a)⁻¹ * g) := (mul_inv_cancel_left _ _).symm
  nth_rw 1 [d]
  rw [map_mul,B.reverse,MulAut.conj_apply,j.symm.mul_inv_cancel,←mul_assoc]

end Wing

end QIso.Supplement.Octagon
