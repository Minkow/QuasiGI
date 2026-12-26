import Supplement.AffinePolar.Field

/-!
# Recovering the multiplier

Pull back the form in the second coordinate. The representing
vector in the first coordinate depends additively on its argument.
The scalar lemma applies a second time, with no comparison of the
two involutions.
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

variable [Finite V] {A : V ≃+ W} {τ : K ≃+* K}

theorem adjoint (O : Model K V) (D : Model K W) (s : ∀ a : K, ∀ x, A (a • x) = τ a • A x) :
    ∃ F : V →+ V, ∀ x y, D.B (A x) (A y) = τ (O.B (F x) y) := by
  let l (x : V) : Dual K V := {
    toFun y := τ.symm (D.B (A x) (A y))
    map_add' a b := by rw [map_add,D.B.add,map_add]
    map_smul' a y := by rw [s,D.B.scale,map_mul,τ.symm_apply_apply]; rfl }
  choose f h using fun x => represents O.B (l x)
  have t (x y : V) : O.B (f x) y = τ.symm (D.B (A x) (A y)) :=
    DFunLike.congr_fun (h x) y
  have m (x y : V) : f (x+y) = f x + f y := by
    apply sub_eq_zero.mp
    apply O.B.reg
    intro v
    rw [O.B.sub_left,O.B.add_left,t,t,t,map_add,D.B.add_left,map_add,sub_self]
  exact ⟨AddMonoidHom.mk' f m,fun x y => (τ.symm_apply_eq.mp (t x y).symm)⟩

theorem Rays.multiplier [Finite K] (h : Rays O D A) (d : 3 ≤ finrank K V)
    (s : ∀ a : K, ∀ x, A (a • x) = τ a • A x) :
    ∃ c : K, c ≠ 0 ∧ ∀ x y, D.B (A x) (A y) = c * τ (O.B x y) := by
  obtain ⟨F,t⟩ := adjoint O D s
  have k : Fixed O F := by
    constructor
    · intro x a
      have m : F x ∈ (K ∙ x : Submodule K V) := by
        by_contra p
        obtain ⟨l,z,r⟩ := functional p
        obtain ⟨v,e⟩ := represents O.B l
        have b : O.B v x = 0 := (DFunLike.congr_fun e x).trans (z _ (mem_span_singleton_self _))
        have u := (h.orth x a v).mp (O.B.flip_zero b)
        rw [t,map_eq_zero] at u
        exact one_ne_zero (r.symm.trans ((DFunLike.congr_fun e (F x)).symm.trans
          (O.B.flip_zero u)))
      obtain ⟨c,w⟩ := mem_span_singleton.mp m
      exact ⟨c,w.symm⟩
    intro x a v p
    have b := D.B.flip_zero ((h.orth x a v).mp p)
    rw [t,map_eq_zero] at b
    exact O.B.flip_zero b
  obtain ⟨a,b⟩ := k.scalar d
  have r (x y : V) : D.B (A x) (A y) = τ (O.B.σ a) * τ (O.B x y) := by
    rw [t,b,O.B.scale_left,map_mul]
  refine ⟨_,fun e => ?_,r⟩
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  apply n
  apply A.injective
  rw [map_zero]
  apply D.B.reg
  intro w
  obtain ⟨z,rfl⟩ := A.surjective w
  rw [r,e,zero_mul]

end QIso.Supplement.AffinePolar
