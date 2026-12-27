import Quasigroup.TwinCoreAction
import Quasigroup.TwinProjectiveCore

/-!
# A prescribed central-quotient isomorphism

The full fibre product has the given quotient map as its graph.
Its derived subgroup projects onto both groups by perfection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ExactLift
open Subgroup Module Submodule Twins Moving
universe u v w i j

variable {A : Type u} [Group A] {B : Type v} [Group B]
variable (α : (A ⧸ center A) ≃* (B ⧸ center B))

def fibre : Subgroup (A × B) :=
  (α.toMonoidHom.comp ((QuotientGroup.mk' (center A)).comp (MonoidHom.fst A B))).eqLocus
    ((QuotientGroup.mk' (center B)).comp (MonoidHom.snd A B))

theorem mem {a : A} {b : B} :
    (a,b) ∈ fibre α ↔ α (QuotientGroup.mk a) = QuotientGroup.mk b := Iff.rfl

def pair : Pair (fibre α) A B where
  x := (MonoidHom.fst A B).comp (fibre α).subtype
  y := (MonoidHom.snd A B).comp (fibre α).subtype
  left a := by
    obtain ⟨b,h⟩ := QuotientGroup.mk'_surjective (center B) (α (QuotientGroup.mk a))
    exact ⟨⟨(a,b),(mem α).mpr h.symm⟩,rfl⟩
  right b := by
    obtain ⟨a,h⟩ := QuotientGroup.mk'_surjective (center A) (α.symm (QuotientGroup.mk b))
    exact ⟨⟨(a,b),(mem α).mpr (α.apply_eq_iff_eq_symm_apply.mpr h)⟩,rfl⟩
  faithful _ x y := Subtype.ext (Prod.ext x y)

theorem agrees (g : fibre α) :
    α (QuotientGroup.mk ((pair α).x g)) = QuotientGroup.mk ((pair α).y g) := g.property

theorem proper (q : Quasi B) : ¬(pair α).Full := by
  intro h
  letI := q.simple
  obtain ⟨x,t⟩ := exists_ne (1 : B ⧸ center B)
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (center B) x
  obtain ⟨g,v,w⟩ := h 1 b
  have r := agrees α g
  rw [v,w,QuotientGroup.mk_one,map_one] at r
  exact t r.symm

variable (p : Quasi A) (q : Quasi B)

theorem graph : (pair α).graph p q (proper α q) = α := by
  apply MulEquiv.ext
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (center A) x
  obtain ⟨g,rfl⟩ := (pair α).left a
  exact ((pair α).graph_eq p q (proper α q) g).trans (agrees α g).symm

abbrev derived := (⁅(⊤ : Subgroup (fibre α)),⊤⁆ : Subgroup (fibre α))

def core : (pair α).Core (derived α) where
  inc := (derived α).subtype
  inj := (derived α).subtype_injective
  inside g := g.property
  left a := by
    obtain ⟨g,h,v⟩ := mem_map.mp (show a ∈ (derived α).map (pair α).x by
      rw [(pair α).derived_full p]; trivial)
    exact ⟨⟨g,h⟩,v⟩
  right b := by
    obtain ⟨g,h,v⟩ := mem_map.mp (show b ∈ (derived α).map (pair α).y by
      rw [show (derived α).map (pair α).y = ⊤ from (pair α).flip.derived_full q]; trivial)
    exact ⟨⟨g,h⟩,v⟩

theorem unique {e e' : A ≃* B} (h : Pair.Lifts α e)
    (k : Pair.Lifts α e') (p : Quasi A) (q : Quasi B) : e = e' :=
  (core α p q).unique p q (proper α q)
    (by rw [Pair.Core.graphMap,graph]; exact h) (by rw [Pair.Core.graphMap,graph]; exact k)

end QIso.Supplement.ExactLift
