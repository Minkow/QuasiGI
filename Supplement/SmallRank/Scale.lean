import Supplement.LowPolar.Fixed
import Supplement.PolarPair.Included

/-!
# Scaling one hyperbolic pair

The diagonal of a fixed-field unit is an isometry. Its square
lies in the derived group and fixes the whole perpendicular space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open LowPolar Trim

def planePair (C : Chart O n) (i : Fin n) : Pair O :=
  ⟨E C i,F C i,(singE C _).1,(singF C _).1,by rw [FE,if_pos rfl],
    (singE C _).2,(singF C _).2⟩

theorem axis_perp (P : Pair O) (t : Kˣ) (x : V) (p : O.B P.u x = 0) (q : O.B P.v x = 0) :
    axis P t x = x := by
  have m : x ∈ P.part.rest := by
    apply (P.part.orth _).mpr
    intro y
    change O.B (y.1 • P.u + y.2 • P.v) x = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,p,q,mul_zero,mul_zero,zero_add]
  have h := action P t (0,0) ⟨x,m⟩
  simp only [mul_zero,Sesqui.Part.apply,show (0,0) = (0 : K × K) from rfl,map_zero,
    zero_add] at h
  exact h

variable (C) {i j : Fin n}

theorem diag_E (a : Kˣ) (i j : Fin n) :
    axis (planePair C i) a (E C j) = (if i = j then (a : K) else 1) • E C j := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    exact first (planePair C i) a
  rw [if_neg e,one_smul]
  exact axis_perp _ _ _ (EE _ _ _) (by change O.B (F C i) (E C j) = 0; rw [FE,if_neg e])

theorem diag_F (a : Kˣ) (i j : Fin n) :
    axis (planePair C i) a (F C j) =
      (if i = j then ((a⁻¹ : Kˣ) : K) else 1) • F C j := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    exact second (planePair C i) a
  rw [if_neg e,one_smul]
  exact axis_perp _ _ _ (by change O.B (E C i) (F C j) = 0; rw [EF,if_neg e]) (FF _ _ _)

theorem diag_tail (a : Kˣ) (i : Fin n) (u : C.W) :
    axis (planePair C i) a (tail C u) = tail C u :=
  axis_perp _ _ _ (E_tail _ _ _) (F_tail _ _ _)

end QIso.Supplement.SmallRank
