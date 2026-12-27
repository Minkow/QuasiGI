import Supplement.Shears.Independent

/-!
# The two abelian pairs in the split characteristic-three case

The first pair is (3α+β,3α+2β), the second (α+β,2α+β).
The two simple root groups shear different pairs. Each coroot
fixes the target in the other pair, although it need not fix
its source.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Equiv Multiplicative
universe w

abbrev Four (F : Type v) := (F × F) × (F × F)

structure RootPair (ι : Multiplicative (Four F) →* G) (σ : Four F ≃+ Four F) where
  nonzero : ι (ofAdd (σ ((0,1),(0,0)))) ≠ 1
  weight : Fˣ → F
  shear : ∀ u : F, ∃ g : G, ∀ x y z t,
    MulAut.conj g (ι (ofAdd (σ ((x,y),(z,t))))) =
      ι (ofAdd (σ ((x,y+u*x),(z,t))))
  diagonal : ∀ a : Fˣ, ∃ g : G, ∀ x y z t,
    MulAut.conj g (ι (ofAdd (σ ((x,y),(z,t))))) =
      ι (ofAdd (σ ((↑a⁻¹*x,a*y),(weight a*z,t))))

namespace RootPair
variable {ι : Multiplicative (Four F) →* G} {σ : Four F ≃+ Four F}
variable (R : RootPair ι σ)

def raise (a : Fˣ) (u : F) : Four F →+ Four F :=
  AddMonoidHom.mk' (fun p => ((↑a⁻¹*p.1.1,(a:F)*(p.1.2+u*p.1.1)),(R.weight a*p.2.1,p.2.2))) (by
    rintro ⟨⟨x,y⟩,z,t⟩ ⟨⟨d,e⟩,f,g⟩
    simp [mul_add]
    ring)

def move (a : Fˣ) (u : F) :=
  σ.toAddMonoidHom.comp ((R.raise a u).comp σ.symm.toAddMonoidHom)

theorem shifted (a : Fˣ) (u x y z t : F) :
    R.move a u (σ ((x,y),(z,t))) = σ ((↑a⁻¹*x,(a:F)*(y+u*x)),(R.weight a*z,t)) := by
  simp [move,raise]

def direction : Shears.Direction ι F F where
  axis := AddMonoidHom.mk' (fun y => σ ((0,y),(0,0))) (by
    intro x y
    rw [←map_add]
    simp)
  nonzero := R.nonzero
  start x := σ ((x,0),(0,0))
  base a x := σ ((↑a⁻¹*x,0),(0,0))
  pair := (· * ·)
  onto := by
    intro u v n z
    exact ⟨z/(u-v),by simp only [←sub_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr n)]⟩
  move := R.move
  scale a t z := by simp [shifted]
  shift a t x := by simp [shifted,←map_add]
  conjugate := by
    intro a u
    obtain ⟨g,r⟩ := R.shear u
    obtain ⟨h,s⟩ := R.diagonal a
    refine ⟨h*g,?_⟩
    intro b
    obtain ⟨⟨⟨x,y⟩,z,t⟩,rfl⟩ := σ.surjective b
    rw [map_mul,MulAut.mul_apply,r,s,R.shifted]

theorem fixed (a : Fˣ) (u t : F) : R.direction.move a u (σ ((0,0),(0,t))) =
    σ ((0,0),(0,t)) := by
  rw [show R.direction.move = R.move from rfl,R.shifted]
  simp

end RootPair

structure DoubleRoots (F G : Type v) [Field F] [Group G] where
  block : Multiplicative (Four F) →* G
  long : RootPair block (AddEquiv.refl _)
  short : RootPair block AddEquiv.prodComm

theorem DoubleRoots.degree [Finite F] (R : DoubleRoots F G) (size : 2 < Nat.card F)
    {X : Type w} [Finite X] (ρ : G →* Perm X) (i : Function.Injective ρ) :
    2 * ((Nat.card F - 1) * Nat.card F) ≤ Nat.card X :=
  R.long.direction.joint R.short.direction size (fun a t z => R.long.fixed a t z)
    (fun a t z => R.short.fixed a t z) 0 i

end QIso.Supplement.Hexagon
