import Supplement.Conic.Shears

/-!
# The lifted action is a homomorphism

An isometry is determined on the cone since its vectors span
the ambient space. Existence can therefore be checked on the
two elementary subgroups of the special linear group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Conic
open Module Submodule Subgroup Polar Isometry PolarPair
open Recognition SmallRank Hyperbolic
open _root_.Matrix (SpecialLinearGroup)
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O}
  {F : Type v} [Field F] [Algebra K F]

namespace Data
variable (D : Data P F)

local notation "S" => SpecialLinearGroup (Fin 2) F
local notation "L" => SpecialLinearGroup.toLin'
local notation "G" => V ≃ₗ[K] V
variable {g h : V ≃ₗ[K] V} {A : SpecialLinearGroup (Fin 2) F}

def image (v : Fin 2 → F) := D.vec (v 0) (v 1)

def Acts (A : S) (g : G) : Prop := ∀ v, g (D.image v) = D.image (L A v)

theorem equal (b : D.Acts A g) (c : D.Acts A h) : g = h := by
  have e (x y : F) : g (D.vec x y) = h (D.vec x y) := (b ![x,y]).trans (c ![x,y]).symm
  have u : g P.u = h P.u := by
    have k := e 1 0
    simp only [vec,D.origin,map_one,mul_one,map_zero,mul_zero,zero_smul,add_zero,map_smul] at k
    exact (smul_right_injective V D.pn) k
  have w : g P.v = h P.v := by
    simpa only [vec,D.origin,mul_zero,zero_smul,zero_add,map_one,one_smul,zero_mul,map_zero,add_zero]
      using e 0 1
  have r (z : P.part.rest) : g z.val = h z.val := by
    obtain ⟨x,rfl⟩ := D.i.surjective z
    have k := e x 1
    rw [vec,D.unit,mul_one,map_add g,map_add g,map_smul,map_smul,u,w,
      map_add h,map_add h,map_smul,map_smul] at k
    exact add_left_cancel k
  ext x
  have t := P.recover x
  rw [P.part.apply] at t
  change (P.read x).1 • P.u + (P.read x).2 • P.v + (P.project x).val = x at t
  rw [←t,map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,u,w,r]

def lifts (H : Subgroup G) : Subgroup S where
  carrier := {a | ∃ g ∈ H, D.Acts a g}
  one_mem' := ⟨1,H.one_mem,fun x => by rw [map_one]; rfl⟩
  mul_mem' {a b} := by
    rintro ⟨g,m,r⟩ ⟨h,n,s⟩
    exact ⟨g*h,H.mul_mem m n,fun x => by
      rw [LinearEquiv.mul_apply,s,r,map_mul,LinearEquiv.mul_apply]⟩
  inv_mem' {a} := by
    rintro ⟨g,m,r⟩
    refine ⟨g⁻¹,H.inv_mem m,fun x => ?_⟩
    apply g.injective
    rw [r,←LinearEquiv.mul_apply,mul_inv_cancel,←LinearEquiv.mul_apply,←map_mul,
      mul_inv_cancel,map_one]
    rfl

theorem represent {H : Subgroup G} (t : D.lifts H = ⊤) :
    ∃ f : S →* G, (∀ a, f a ∈ H) ∧ ∀ a, D.Acts a (f a) := by
  have u (a : S) : ∃ g ∈ H, D.Acts a g :=
    show a ∈ D.lifts H by rw [t]; trivial
  choose f k r using u
  exact ⟨{ toFun := f
           map_one' := D.equal (r _) (fun x => by rw [map_one]; rfl)
           map_mul' := fun a b => D.equal (r _) (fun x => by
             rw [LinearEquiv.mul_apply,r,r,map_mul,LinearEquiv.mul_apply]) },k,r⟩

theorem move {i j : Fin 2} (ij : i ≠ j) (t : F) (v : Fin 2 → F) :
    L (BlockTest.move F ij t) v = v + Function.update (0 : Fin 2 → F) i (t * v j) := by
  rw [SpecialLinearGroup.toLin'_apply,Matrix.toLin'_apply]
  simp [BlockTest.move,Matrix.transvection,Matrix.add_mulVec,Matrix.single_mulVec]

theorem acts_upper {c : K} (i : g ∈ fullGroup O) (t : F) (l : Slide O P.u (D.off t) c g) :
    D.Acts (BlockTest.move F (by decide : (0 : Fin 2) ≠ 1) t) g := by
  intro v
  rw [move]
  simpa [image] using D.upper i t l (v 0) (v 1)

theorem acts_lower {c : K} (i : g ∈ fullGroup O) (t : F) (l : Slide O P.v (D.down t) c g) :
    D.Acts (BlockTest.move F (by decide : (1 : Fin 2) ≠ 0) t) g := by
  intro v
  rw [move]
  simpa [image] using D.lower i t l (v 0) (v 1)

end Data
end QIso.Supplement.Conic
