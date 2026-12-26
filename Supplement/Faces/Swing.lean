import Supplement.Recognition.ExtensionOrbit

/-!
# Extensions of a totally singular space

We move a new direction up to scale while fixing the previous
space pointwise. Two directions admitting a common opposite
direction are conjugate by a translation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Faces
open Module Submodule Polar Isometry Recognition
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W L : Submodule K V} {x y z r : V}

def Swing (O : Model K V) (W : Submodule K V) (x y : V) : Prop :=
  ∃ g : Derived O, (∀ w ∈ W, g.val w = w) ∧ ∃ c : K, c ≠ 0 ∧ g.val x = c • y

theorem Swing.trans (a : Swing O W x y) (b : Swing O W y z) : Swing O W x z := by
  obtain ⟨g,h,c,n,e⟩ := a
  obtain ⟨f,k,d,m,p⟩ := b
  refine ⟨f*g,fun w t => (congrArg f.val (h w t)).trans (k w t),c*d,mul_ne_zero n m,?_⟩
  change f.val (g.val x) = _
  rw [e,map_smul,p,smul_smul]

variable [Finite K] [Finite V] (hi : 5 ≤ finrank K V)
include hi

theorem pivot (a : Extends O W x) (b : Extends O W y) (h : Singular O z)
    (o : z ∈ perp O.B W) (m : O.B z x ≠ 0) (n : O.B z y ≠ 0) :
    Swing O W x y := by
  let i := (O.B z x)⁻¹
  let j := (O.B z y)⁻¹
  have p : O.B z (i • x) = 1 := by rw [O.B.scale,inv_mul_cancel₀ m]
  have q : O.B z (j • y) = 1 := by rw [O.B.scale,inv_mul_cancel₀ n]
  have s := a.good.scale i
  have t := b.good.scale j
  obtain ⟨g,l,k,e⟩ := Simplicity.at_pivot hi h p q (t.1.trans s.1.symm) (t.2.trans s.2.symm)
  have ni : i ≠ 0 := inv_ne_zero m
  refine ⟨⟨g,Simplicity.contained O l⟩,?_,i⁻¹*j,mul_ne_zero (inv_ne_zero ni) (inv_ne_zero n),?_⟩
  · intro w u
    exact k _ (o _ u) (by rw [O.B.scale_left,O.B.scale_left,a.orth _ u,b.orth _ u,mul_zero,mul_zero])
  rw [map_smul] at e
  exact (inv_smul_smul₀ ni (g x)).symm.trans
    ((congrArg (i⁻¹ • ·) e).trans (smul_smul _ _ _))

theorem across (a : Extends O W x) (b : Extends O W y) (h : O.B x y = 0) :
    Swing O W x y := by
  obtain ⟨v,k,u,r⟩ := common_partner O a.out b.out
  obtain ⟨c,s,p,q⟩ := O.adjust a.good.1 a.good.2 u
  exact pivot hi a b ⟨p,q⟩ ((perp O.B W).add_mem k ((perp O.B W).smul_mem _ a.orth))
    (s.trans_ne one_ne_zero) (by rw [O.B.add_left,O.B.scale_left,h,mul_zero,add_zero]; exact r)

theorem among_three (a : Extends O W x) (b : Extends O W y) (c : Extends O W z) :
    Swing O W x y ∨ Swing O W x z ∨ Swing O W y z := by
  by_cases m : O.B z x = 0
  · exact Or.inr (Or.inl (across hi a c (O.B.flip_zero m)))
  by_cases n : O.B z y = 0
  · exact Or.inr (Or.inr (across hi b c (O.B.flip_zero n)))
  exact Or.inl (pivot hi a b c.good c.orth m n)

end QIso.Supplement.Faces
