import Supplement.Faces.Spaces
import Supplement.Simplicity.Normal

/-!
# Maximality of each transported point stabilizer

The line action and the map from the derived group need not use
the same identification of the quotient. Either orbital alone
connects any two distinct points in two steps.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Faces
open Module Submodule Polar Isometry Recognition
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W L : Submodule K V} {x y z r : V}

variable [Finite K] [Finite V] (hi : 5 ≤ finrank K V)
  {G : Type u} [Group G] (C E : Cover (Recognition.Derived O) G)
include hi

theorem coatom (X : PolarPoint O) :
    IsCoatom ((stab (polarAction C) X).comap E.π) := by
  let F (g : Recognition.Derived O) := polarAction C (E.π g) X
  let A := (stab (polarAction C) X).comap E.π
  have law (a b : Recognition.Derived O) : a⁻¹*b ∈ A ↔ F a = F b := by
    rw [Subgroup.mem_comap,map_mul,map_inv,stab_iff]
  constructor
  · obtain ⟨Y,o⟩ := opposite X
    obtain ⟨y,m⟩ := polar_transitive C hi X Y
    obtain ⟨g,rfl⟩ := E.onto y
    intro e
    have l : g ∈ A := by unfold A; rw [e]; trivial
    exact nonorth_ne o ((show F g = X from l).symm.trans m)
  intro B h
  obtain ⟨g,m,n⟩ := Set.not_subset.mp (not_le_of_gt h)
  have k : X ≠ F g := fun p => n p.symm
  have step {a b : Recognition.Derived O} (t : a ∈ B) (l : F a = F b) : b ∈ B := by
    simpa only [mul_inv_cancel_left] using B.mul_mem t (h.le ((law _ _).mpr l))
  apply top_unique
  intro b _
  by_cases d : X = F b
  · exact h.le (show b ∈ A from d.symm)
  obtain ⟨Z,r,s,l,i,j,t⟩ := Simplicity.walk hi C k d
  obtain ⟨a,rfl⟩ := E.onto r
  obtain ⟨c,rfl⟩ := E.onto s
  have v : a ∈ B := h.le (show a ∈ A from l)
  have u : F (a*g) = Z := by unfold F; rw [map_mul,map_mul,Equiv.Perm.mul_apply]; exact i
  have w : c ∈ B := step (B.mul_mem v m) (u.trans j.symm)
  exact step (B.mul_mem w m) (by unfold F; rw [map_mul,map_mul,Equiv.Perm.mul_apply]; exact t)

omit [Finite K] [Finite V] hi in
def hold (O : Model K V) (U : Submodule K V) : Subgroup (Recognition.Derived O) where
  carrier := {g | push g U = U}
  one_mem' := push_one O U
  mul_mem' {g f} h k := by
    change push (g*f) U = U
    rw [push_mul,show push f U = U from k]
    exact h
  inv_mem' {g} h := by
    have t := push_inv g U
    rw [show push g U = U from h] at t
    exact t

theorem proper (t : Totally O U) (n : U ≠ ⊥) : hold O U ≠ ⊤ := by
  obtain ⟨x,m,r⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨y,p⟩ := O.unit r
  have s := t.singular m
  obtain ⟨c,b,f,h⟩ := O.adjust s.1 s.2 p
  have k : y+c•x ≠ 0 := fun e => one_ne_zero (b.symm.trans (by rw [e,O.B.zero_left]))
  obtain ⟨g,l,w⟩ := Simplicity.singular hi r k s ⟨f,h⟩
  let a : Recognition.Derived O := ⟨g,Simplicity.contained O l⟩
  intro eq
  have v : push a U = U := show a ∈ hold O U by rw [eq]; trivial
  have i := pushed a m
  rw [v,show a.val x = _ from w] at i
  exact one_ne_zero (b.symm.trans (t.1 _ i _ m))

theorem exact_stabilizer (X : PolarPoint O) (t : Totally O U) (n : U ≠ ⊥)
    (h : Preserves ((stab (polarAction C) X).comap E.π) U) :
    (stab (polarAction C) X).comap E.π = hold O U := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have l : (stab (polarAction C) X).comap E.π ≤ hold O U := fun g m =>
    show push g U = U from Submodule.eq_of_le_of_finrank_eq (push_le g (h g m)) (dim _ _)
  exact l.eq_or_lt.resolve_right fun b => proper hi t n ((coatom hi C E X).2 _ b)

end QIso.Supplement.Faces
