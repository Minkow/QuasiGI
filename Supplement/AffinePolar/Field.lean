import Supplement.AffinePolar.Plane
import Supplement.Coordinates

/-!
# Recovering the field

Conjugate each scalar by the additive chart map. The resulting
endomorphisms fix every singular direction and its perpendicular.
Their unique scalar coefficients define a field automorphism.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AffinePolar
open Module Submodule Recognition Isometry
open Polar hiding step
universe v u
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {O : Model K V} {D : Model K W} {x y z : V} {a b c : K}

structure Rays (O : Model K V) (D : Model K W) (A : V ≃+ W) : Prop where
  line : ∀ x, Singular O x → ∀ c : K, ∃ a : K, A (a • x) = c • A x
  orth : ∀ x, Singular O x → ∀ z, O.B x z = 0 ↔ D.B (A x) (A z) = 0

variable {A : V ≃+ W} (h : Rays O D A)

include h in
theorem Rays.pull (a : K) :
    Fixed O (AddMonoidHom.mk' (fun x => A.symm (a • A x)) (by
      intro x y
      simp only [map_add,smul_add])) := by
  constructor
  · intro x s
    obtain ⟨c,e⟩ := h.line x s a
    exact ⟨c,A.symm_apply_eq.mpr e.symm⟩
  intro x s y p
  rw [h.orth x s]
  change D.B (A x) (A (A.symm (a • A y))) = 0
  rw [A.apply_symm_apply,D.B.scale,(h.orth x s y).mp p,mul_zero]

include h in
theorem Rays.field [Finite V] [Finite K]
    (d : 3 ≤ finrank K V ∨ (finrank K V = 2 ∧ LowPolar.SplitCase O ∧
      ∃ P : Pair O, ∀ a t : K, A.symm (a • A (t • P.v)) = t • A.symm (a • A P.v))) :
    ∃ τ : K ≃+* K, ∀ a : K, ∀ x, A (a • x) = τ a • A x := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  have scalar (a : K) : ∃ c : K, ∀ x, A.symm (a • A x) = c • x := by
    rcases d with p | ⟨r,s,P,f⟩
    · exact (h.pull a).scalar p
    exact (h.pull a).on_plane r P s (f a)
  choose σ e using scalar
  have b (a : K) (v : V) : A (σ a • v) = a • A v := A.symm_apply_eq.mp (e a v) |>.symm
  have k {a b : K} (e : A (a • x) = A (b • x)) : a = b :=
    smul_left_injective K n (A.injective e)
  let t : K →+* K := {
    toFun := σ
    map_zero' := k (by rw [b,zero_smul,zero_smul,map_zero])
    map_one' := k (by rw [b,one_smul,one_smul])
    map_add' a c := k (by rw [add_smul,map_add,b,b,b,add_smul])
    map_mul' a c := k (by rw [b,mul_smul,mul_smul,b,b]) }
  let τ := RingEquiv.ofBijective t ⟨t.injective,Finite.surjective_of_injective t.injective⟩
  refine ⟨τ.symm,fun a v => ?_⟩
  have f : σ (τ.symm a) = a := τ.apply_symm_apply a
  have u := b (τ.symm a) v
  rwa [f] at u

end QIso.Supplement.AffinePolar
