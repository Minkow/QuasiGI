import Supplement.Shears.Restricted
import Supplement.Index.Choices

/-!
# Characters moved by scalings and shears

Only the central coordinate and the differences between shears
matter. The other summands may depend on the scale. No complement
need be invariant, and no scalar action on the shear labels is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Shears
open Equiv Subgroup MulAction Index
universe v w u t

variable {G F A V : Type v} [Group G] [Field F] [AddCommGroup A]
  {ι : Multiplicative A →* G}

structure Direction (ι : Multiplicative A →* G) (F V : Type v) [Field F] where
  axis : F →+ A
  nonzero : ι (Multiplicative.ofAdd (axis 1)) ≠ 1
  start : V → A
  base : Fˣ → V → A
  pair : V → V → F
  onto : ∀ u v, u ≠ v → Function.Surjective (fun x => pair u x - pair v x)
  move : Fˣ → V → A →+ A
  scale : ∀ a t z, move a t (axis z) = axis (a*z)
  shift : ∀ a t x, move a t (start x) = base a x + axis (a*pair t x)
  conjugate : ∀ a t, ∃ g : G, ∀ x : A,
    ι (Multiplicative.ofAdd (move a t x)) = MulAut.conj g (ι (Multiplicative.ofAdd x))

namespace Direction
variable (D : Direction ι F V) {Z : Type t} [CommGroup Z]

abbrev line : Multiplicative F →* Multiplicative A :=
  AddMonoidHom.toMultiplicative D.axis

def label (χ : Multiplicative A →* Z) (z : F) := χ (Multiplicative.ofAdd (D.axis z))

theorem add (χ : Multiplicative A →* Z) : AdditiveLabel (D.label χ) := by
  intro a b
  rw [label,label,label,map_add,←map_mul]
  rfl

theorem active (χ : Multiplicative A →* Z) :
    χ.comp D.line ≠ 1 ↔ ∃ z, D.label χ z ≠ 1 := by
  constructor
  · intro h
    by_contra! k
    exact h (MonoidHom.ext (fun z => k z.toAdd))
  rintro ⟨z,h⟩ e
  exact h (DFunLike.congr_fun e (Multiplicative.ofAdd z))

def pull (χ : Multiplicative A →* Z) (a : Fˣ) (t : V) :=
  χ.comp (AddMonoidHom.toMultiplicative (D.move a t))

theorem eval (χ : Multiplicative A →* Z) (a : Fˣ) (t : V) (x : A) :
    D.pull χ a t (Multiplicative.ofAdd x) = χ (Multiplicative.ofAdd (D.move a t x)) := rfl

theorem changed (χ : Multiplicative A →* Z) (a : Fˣ) (t : V) (z : F) :
    D.label (D.pull χ a t) z = D.label χ (a*z) := by
  rw [label,eval,scale,label]

theorem survives {χ : Multiplicative A →* Z} (b : χ.comp D.line ≠ 1) (a : Fˣ) (t : V) :
    (D.pull χ a t).comp D.line ≠ 1 := by
  obtain ⟨z,h⟩ := (D.active χ).mp b
  apply (D.active _).mpr
  refine ⟨z/a,?_⟩
  rwa [changed,mul_div_cancel₀ _ a.ne_zero]

theorem distinguish {χ : Multiplicative A →* Z} (b : χ.comp D.line ≠ 1) :
    Function.Injective (fun p : Fˣ × V => D.pull χ p.1 p.2) := by
  have h := (D.active χ).mp b
  rintro ⟨a,t⟩ ⟨d,u⟩ e
  change D.pull χ a t = D.pull χ d u at e
  have k : a = d := by
    apply Units.ext
    apply Index.separates (D.add χ) h
    intro z
    rw [←D.changed χ a t,←D.changed χ d u,e]
  subst d
  congr 1
  by_contra n
  obtain ⟨z,nz⟩ := h
  obtain ⟨x,r⟩ := D.onto t u n (z/a)
  change D.pair t x - D.pair u x = z/a at r
  have y : (a : F) * D.pair t x = z + a * D.pair u x := by
    rw [←sub_eq_iff_eq_add,←mul_sub,r,mul_div_cancel₀ _ a.ne_zero]
  have j := DFunLike.congr_fun e (Multiplicative.ofAdd (D.start x))
  rw [eval,eval,shift,shift,y,map_add D.axis,add_comm (D.axis z),←add_assoc] at j
  apply nz
  let s := Multiplicative.ofAdd (D.base a x + D.axis (a * D.pair u x))
  apply mul_left_cancel (a := χ s)
  rw [label,←map_mul,mul_one]
  exact j

end Direction

end QIso.Supplement.Shears
