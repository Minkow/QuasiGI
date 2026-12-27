import Supplement.Lattice.Fork
import Supplement.Lattice.Orbit
import Supplement.Panels.Frame

/-!
# Root subgroups and the integral lattice

The data specify the two simple subgroups of each sign, the effect of
the rank-one reflections and a one-sided commutator inclusion. The
labels away from roots are immaterial.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

structure Roots (P : Form I) (K G : Type v) [Field K] [Group G] where
  frame : Panels.Frame I (fun _ => K) G
  A : Vector I → Subgroup G
  pos : ∀ i, A (simple i) = frame.pos i
  neg : ∀ i, A (-simple i) = frame.neg i
  motion : ∀ i x, P.Root x → move (frame.axis i).s (A x) = A (P.reflect i x)
  bracket : ∀ x y, P.Root x → P.Root y → P.B x y = -1 → A (x+y) ≤ ⁅A x,A y⁆

namespace Roots
variable (D : Roots P K G)
abbrev R (i : I) := D.frame.axis i

def n (l : List I) := (l.map (fun i => (D.R i).s)).prod

theorem n_append (l t : List I) : D.n (l++t) = D.n l * D.n t := by
  rw [n,List.map_append,List.prod_append]; rfl

theorem n_cons (i : I) (l : List I) : D.n (i::l) = (D.R i).s * D.n l := rfl

theorem rotate (l : List I) {x : Vector I} (h : P.Root x) :
    move (D.n l) (D.A x) = D.A (P.word l x) := by
  induction l with
  | nil => exact move_one _
  | cons i l ih =>
    rw [n_cons,move_mul,ih]
    exact D.motion i _ (P.word_root l h)

def inside (H : Subgroup G) : Set (Vector I) := {x | P.Root x ∧ D.A x ≤ H}

variable {H : Subgroup G}

theorem invariant {l : List I} (h : D.n l ∈ H) :
    ∀ x ∈ D.inside H, P.word l x ∈ D.inside H := by
  rintro x ⟨r,c⟩
  refine ⟨P.word_root l r,?_⟩
  rw [←D.rotate l r]
  exact (move_le _ c).trans (move_iff.mpr (le_normalizer h)).le

theorem close : ∀ x ∈ D.inside H, ∀ y ∈ D.inside H,
    P.B x y = -1 → x + y ∈ D.inside H := by
  rintro x ⟨r,c⟩ y ⟨s,d⟩ e
  exact ⟨P.add_root r s e,(D.bracket x y r s e).trans
    ((commutator_mono c d).trans H.commutator_le_self)⟩

/-- One root subgroup and the rotation generate the whole group. -/
theorem full [Finite I] (F : Fork P)
    (h : D.n F.order ∈ H) (start : (D.R F.start).pos ≤ H) : H = ⊤ := by
  have k : simple F.start ∈ D.inside H := ⟨P.root _,by rw [D.pos]; exact start⟩
  have m := F.cyclic (fun _ hx => P.stable (D.invariant h) hx) (AddSubgroup.subset_closure k)
  have t : ∀ x, P.Root x → x ∈ AddSubgroup.closure (D.inside H) → D.A x ≤ H :=
    fun _ hx e => (P.recover F.distinct F.all (fun _ hy => hy.1)
      (D.invariant h) D.close hx e).2
  apply D.frame.span
  · intro i
    change D.frame.pos i ≤ H
    rw [←D.pos]
    exact t _ (P.root i) (m i)
  intro i
  change D.frame.neg i ≤ H
  rw [←D.neg]
  exact t _ (P.neg (P.root i)) (AddSubgroup.neg_mem _ (m i))

end Roots

end QIso.Supplement.SimplyLaced
