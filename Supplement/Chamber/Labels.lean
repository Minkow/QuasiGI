import Supplement.Chamber.Fixing

/-!
# Field labels for the oriented stabilizer

On each of the two positive root groups a stabilizer element
has a scalar and a prime-field automorphism. These four labels
determine it on the entire group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

variable [Finite K] [Finite F]

omit [Finite G] in
theorem left_weights (C : Coroots L G) : C.left.Weight C.t.range := by
  constructor
  · intro u
    exact ⟨C.pinning.d (u,1),⟨_,rfl⟩,C.pinning.left_weight (u,1)⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨(L.weights z).1,C.left_weight z⟩

omit [Finite G] in
theorem right_weights (C : Coroots L G) : C.right.Weight C.t.range := by
  constructor
  · intro u
    exact ⟨C.pinning.d (1,u),⟨_,rfl⟩,C.pinning.right_weight (1,u)⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨(L.weights z).2,C.right_weight z⟩

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) F]

omit [Algebra (ZMod p) F] in
theorem left_label {a : D.both} (m : a ∈ D.oriented) :
    ∃ u : Kˣ, ∃ σ : K ≃ₐ[ZMod p] K, ∀ x, a.val (C.left.X x) = C.left.X (u*σ x) :=
  C.left.semilinear p (left_weights C) (D.preserves_t a.property) (m.1 true)

omit [Algebra (ZMod p) K] in
theorem right_label {a : D.both} (m : a ∈ D.oriented) :
    ∃ v : Fˣ, ∃ τ : F ≃ₐ[ZMod p] F, ∀ x, a.val (C.right.X x) = C.right.X (v*τ x) :=
  C.right.semilinear p (right_weights C) (D.preserves_t a.property) (m.1 false)

theorem oriented_bound : Nat.card D.oriented ≤ Nat.card C.t.range *
    (Module.finrank (ZMod p) K * Module.finrank (ZMod p) F) := by
  choose u σ l using fun a : D.oriented => D.left_label p a.property
  choose v τ r using fun a : D.oriented => D.right_label p a.property
  let f (a : D.oriented) := ((u a,v a),(σ a,τ a))
  have j : Function.Injective f := by
    intro a b e
    have s : u a = u b := congrArg (fun t => t.1.1) e
    have t : v a = v b := congrArg (fun t => t.1.2) e
    have w : σ a = σ b := congrArg (fun t => t.2.1) e
    have z : τ a = τ b := congrArg (fun t => t.2.2) e
    exact Subtype.ext (D.determined a.property b.property (fun x => by rw [l,l,s,w])
      (fun x => by rw [r,r,t,z]))
  have y := Nat.card_le_card_of_injective f j
  rwa [Nat.card_prod,←torus_card C,Nat.card_prod,IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank] at y

end Gallery

end QIso.Supplement.Hexagon
