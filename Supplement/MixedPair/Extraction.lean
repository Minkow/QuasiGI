import Supplement.MixedPair.Rotation

/-!
# Isolating one nonidentity element in an end root group

The rotated diagonal need not have a prescribed parameter on
the end group. It suffices to know that it has no nonidentity
fixed point there.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

variable {U : Subgroup G} {g t : G}

def Spreads (U : Subgroup G) (t : G) : Prop :=
  ∀ H : Subgroup G, t ∈ H → ∀ x ∈ U, x ≠ 1 → x ∈ H → U ≤ H

def Moves (U : Subgroup G) (t : G) : Prop :=
  ∀ x ∈ U, x ≠ 1 → MulAut.conj t x ∈ U ∧ MulAut.conj t x ≠ x

theorem Moves.transport (h : Moves U t) (g : G) :
    Moves (move g U) (MulAut.conj g t) := by
  rintro _ ⟨x,m,rfl⟩ n
  have v : x ≠ 1 := fun e => n ((congrArg (MulAut.conj g) e).trans (map_one _))
  obtain ⟨b,k⟩ := h x m v
  have a : MulAut.conj (MulAut.conj g t) (MulAut.conj g x) =
      MulAut.conj g (MulAut.conj t x) := by
    simp only [MulAut.conj_apply]
    group
  change MulAut.conj (MulAut.conj g t) (MulAut.conj g x) ∈ move g U ∧
    MulAut.conj (MulAut.conj g t) (MulAut.conj g x) ≠ MulAut.conj g x
  rw [a]
  exact ⟨move_intro g b,(MulAut.conj g).injective.ne k⟩

theorem transitive {R : Axis F G} {a : Fˣ} (h : Weight R t a)
    (e : ∀ z, z ∈ Submonoid.powers a) : Spreads R.pos t := by
  rintro H u _ ⟨x,rfl⟩ n b _ ⟨y,rfl⟩
  exact R.orbit e u h.pos (fun k => n ((congrArg R.X k).trans R.zero)) b y

theorem moves {R : Axis F G} {a : Fˣ} (h : Weight R t a) (e : a ≠ 1) :
    Moves R.pos t := by
  rintro _ ⟨x,rfl⟩ n
  rw [h.pos]
  refine ⟨R.X_mem _,fun j => e (Units.ext ?_)⟩
  exact mul_right_cancel₀ (show x ≠ 0 from fun k => n ((congrArg R.X k).trans R.zero))
    ((R.inj j).trans (one_mul x).symm)

theorem isolate {n x : G} (m : x ∈ U) (p : x ≠ 1)
    (a : Spreads U t) (b : Moves U t) (c : Moves U (MulAut.conj n t))
    (r : Commute t (MulAut.conj n t)) {H : Subgroup G} (l : t ∈ H) (k : x*n ∈ H) :
    U ≤ H ∧ n ∈ H := by
  let z := MulAut.conj n t
  let w := x * (MulAut.conj z x)⁻¹
  obtain ⟨i,j⟩ := c x m p
  have u : w ∈ U := U.mul_mem m (U.inv_mem i)
  have f : w ≠ 1 := fun e => j (mul_inv_eq_one.mp e).symm
  have h : w*z ∈ H := by
    have e : w*z = MulAut.conj (x*n) t := by
      unfold w z
      simp only [MulAut.conj_apply]
      group
    rw [e]
    exact H.mul_mem (H.mul_mem k l) (H.inv_mem k)
  have d : MulAut.conj t w * w⁻¹ ∈ H := by
    have e := H.mul_mem (H.mul_mem (H.mul_mem l h) (H.inv_mem l)) (H.inv_mem h)
    rw [←MulAut.conj_apply,map_mul,show MulAut.conj t z = z from r.mul_inv_cancel,
      mul_inv_rev,←mul_assoc,mul_inv_cancel_right] at e
    exact e
  obtain ⟨s,y⟩ := b w u f
  have q := a H l _ (U.mul_mem s (U.inv_mem u)) (fun v => y (mul_inv_eq_one.mp v)) d
  exact ⟨q,(H.mul_mem_cancel_left (q m)).mp k⟩

end QIso.Supplement.MixedPair
