import Supplement.Ovoid.Squares
import Supplement.RootAction.Sylow

/-!
# Images with nontrivial kernel

A normal subgroup moving any point moves infinity, and hence
carries infinity to zero. Modulo this subgroup the reversal
therefore has an affine representative. Its two conjugation rules
put the image of every torus square in the image of the root
group. Coprimality then kills the squares.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Perm Subgroup
universe v
variable {X A : Type v} [Zero X] [CommGroup A]

namespace Ovoid
variable (C : Ovoid X A)
variable {Y : Type v} [Group Y] (π : C.group →* Y)

theorem moves_top (k : C.Pair) (bad : π.ker ≠ ⊥) :
    ∃ g : C.group, π g = 1 ∧ g.val none ≠ none := by
  by_contra! h
  apply bad
  apply eq_bot_iff.mpr
  intro g m
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Equiv.ext
  intro t
  let s := (C.action k).send t
  have b : s.val none = t := (C.action k).reaches t
  have r := h (s⁻¹ * g * s) (by simp [MonoidHom.mem_ker.mp m])
  change s.val⁻¹ (g.val (s.val none)) = none at r
  change g.val t = t
  simpa only [apply_inv_self,b] using congrArg s.val r

theorem affine_image (k : C.Pair) (bad : π.ker ≠ ⊥) :
    ∃ p a, π C.W = π (C.U p) * π (C.D a) := by
  obtain ⟨g,m,n⟩ := C.moves_top π k bad
  obtain ⟨x,d⟩ := Option.ne_none_iff_exists.mp n
  let y := (C.U x)⁻¹ * g * C.U x
  have b : y.val none = some 0 := by
    change (C.root x)⁻¹ (g.val (C.root x none)) = some 0
    rw [root_top,←d,←show C.root x (some 0) = some x by rw [root_apply,C.shift_zero],
      inv_apply_self]
  have e : (C.action k).act (y⁻¹ * C.W) none = none := by
    change y.val⁻¹ (some 0) = none
    rw [←b,inv_apply_self]
  obtain ⟨p,a,h⟩ := (C.action k).affine e
  change C.U p * C.D a = _ at h
  refine ⟨p,a,?_⟩
  rw [←map_mul,h]
  simp [y,m]

theorem image_square {p : X} {a : A}
    (w : π C.W = π (C.U p) * π (C.D a)) (b : A) :
    ∃ x : C.roots, π (C.D (b^2)) = π x.val := by
  have j : π (C.D b) * π (C.U p) * π (C.D b) = π (C.U p) := by
    have e := congrArg π (C.W_move b)
    rw [map_mul,map_mul,w,←C.D_inv,map_inv,mul_assoc,←map_mul,C.D_mul,
      mul_comm a b,←C.D_mul,map_mul,←mul_assoc,←mul_assoc] at e
    rw [mul_assoc]
    exact eq_inv_mul_iff_mul_eq.mp (mul_right_cancel e)
  let x := (C.U (C.stretch b p))⁻¹ * C.U p
  have m : x ∈ C.roots := C.roots.mul_mem (C.roots.inv_mem ⟨_,rfl⟩) ⟨_,rfl⟩
  refine ⟨⟨x,m⟩,?_⟩
  change _ = π ((C.U (C.stretch b p))⁻¹ * C.U p)
  rw [map_mul,map_inv,eq_inv_mul_iff_mul_eq,←C.D_move,sq,←C.D_mul,map_mul,map_mul,
    map_mul,map_inv,←mul_assoc,inv_mul_cancel_right,j]

theorem kill_squares (k : C.Pair) (bad : π.ker ≠ ⊥) {p : ℕ} [Fact p.Prime]
    (o : RootAction.Orders X A p) (b : A) : π (C.D (b^2)) = 1 := by
  obtain ⟨x,a,e⟩ := C.affine_image π k bad
  obtain ⟨z,t⟩ := C.image_square π e b
  have d : orderOf (π (C.D (b^2))) ∣ Nat.card A := by
    change orderOf ((π.comp C.diagonal) (b^2)) ∣ _
    exact orderOf_dvd_iff_pow_eq_one.mpr (by rw [←map_pow,pow_card_eq_one',map_one])
  have u : orderOf (π (C.D (b^2))) ∣ Nat.card C.roots := by
    rw [t]
    change orderOf ((π.comp C.roots.subtype) z) ∣ _
    exact orderOf_dvd_iff_pow_eq_one.mpr (by rw [←map_pow,pow_card_eq_one',map_one])
  obtain ⟨n,_,q⟩ := o.power
  have c := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr o.coprime).pow_left n
  rw [show Nat.card C.roots = Nat.card X from (C.action k).roots_order,q] at u
  exact orderOf_eq_one_iff.mp ((c.of_dvd_left u).eq_one_of_dvd d)

end Ovoid

end QIso.Supplement
