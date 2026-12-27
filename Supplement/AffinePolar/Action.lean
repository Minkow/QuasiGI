import Supplement.AffinePolar.Refinement
import Supplement.Outer.Duality

/-!
# Recovering representatives in the derived group

Compare a conjugated matrix with its matched representative. Both
are isometries, and their ratio fixes every singular point. Lifting
the projective action therefore requires no perfection hypothesis.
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

variable {e : Equiv.Perm (PolarPoint O)} {A : Coordinates K V K V}
  [Finite K] [Finite V]

theorem central (hi : 3 ≤ finrank K V) {g : V ≃ₗ[K] V} (i : g ∈ fullGroup O)
    (p : ∀ x, x ≠ 0 → Singular O x → ∃ c : K, c ≠ 0 ∧ g x = c • x) :
    g ∈ Subgroup.center (V ≃ₗ[K] V) := by
  have r (x : V) (s : Singular O x) : ∃ c : K, c ≠ 0 ∧ g x = c • x := by
    by_cases n : x = 0
    · exact ⟨1,one_ne_zero,by rw [n,map_zero,smul_zero]⟩
    exact p x n s
  have f : Fixed O g.toLinearMap.toAddMonoidHom := by
    constructor
    · intro x s
      obtain ⟨c,_,h⟩ := r x s
      exact ⟨c,h⟩
    intro x s y b
    obtain ⟨c,n,h⟩ := r x s
    have u := (i.1 x y).trans b
    rw [h,O.B.scale_left] at u
    exact (mul_eq_zero.mp u).resolve_left ((map_ne_zero _).mpr n)
  obtain ⟨a,h⟩ := f.scalar hi
  change ∀ x, g x = a • x at h
  apply Subgroup.mem_center_iff.mpr
  intro l
  apply LinearEquiv.ext
  intro y
  change l (g y) = g (l y)
  rw [h,h,map_smul]

theorem Models.compare (h : Models e A) (hi : PolarRange O)
    {G : Type u} [Group G] {C E : Cover (Recognition.Derived O) G}
    (m : Matches (polarAction C) (polarAction E) e)
    (a b : Recognition.Derived O) (k : C.π a = E.π b) :
    (QuotientGroup.mk (A.move a.val) :
      (V ≃ₗ[K] V) ⧸ Subgroup.center (V ≃ₗ[K] V)) = QuotientGroup.mk b.val := by
  symm
  apply QuotientGroup.eq.mpr
  apply central (by have := hi.dim; omega) ((fullGroup O).mul_mem
    ((fullGroup O).inv_mem (inside O b.property)) (inside O (h.derived hi a)))
  intro y n s
  obtain ⟨x,rfl⟩ := A.e.surjective y
  have l := (h.symm.act _ n s).symm
  change Link e (A.e.symm (A.e x)) (A.e x) at l
  rw [A.e.symm_apply_apply] at l
  have t := l.move m a b k
  obtain ⟨c,u,r⟩ := (h.act _ t.nx t.source).same t
  refine ⟨c,u,?_⟩
  change b.val.symm (A.move a.val (A.e x)) = _
  rw [A.move_apply,r,map_smul,b.val.symm_apply_apply]

theorem Models.carries (h : Models e A) (hi : PolarRange O)
    {β : MulAut (Projectivization (fullGroup O))}
    (f : Induces (Recognition.Derived O).subtype A β) :
    Outer.Direct (Recognition.Derived O).subtype β := by
  refine ⟨A,fun a => ?_⟩
  obtain ⟨b,t⟩ := QuotientGroup.mk'_surjective (Subgroup.center (Recognition.Derived O))
    (β (QuotientGroup.mk a))
  let k : Recognition.Derived O := ⟨_,h.derived hi a⟩
  exact ⟨k,t.symm.trans (restrict_projective k b (f a b t.symm)).symm,
    fun x => (A.move_apply a.val x).symm⟩

end QIso.Supplement.AffinePolar
