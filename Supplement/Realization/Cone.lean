import Supplement.Realization.Rectangle

/-!
# A common domain for ordinary and singular points

A line is usable when its two generating vectors are related. In
the polar case this means perpendicularity. The ordinary case allows
all joins. Thus independent triples can be used directly if no
auxiliary direction outside their span is available.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

structure Cone (K V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  P : V → Prop
  near : V → Submodule K V
  zero : P 0
  scale : ∀ {x}, P x → ∀ a : K, P (a • x)
  add : ∀ {x y}, P x → P y → y ∈ near x → P (x+y)
  self : ∀ {x}, P x → x ∈ near x
  flip : ∀ {x y}, y ∈ near x → x ∈ near y
  fresh : ∀ U : Submodule K V, finrank K U ≤ 3 →
    (∃ z ∉ U, P z ∧ U ≤ near z) ∨ (2 < finrank K U ∧ ∀ x ∈ U, P x → U ≤ near x)
  four : ∀ x y z r, P x → P y → P z → P r →
    z ∈ near x → r ∈ near x → z ∈ near y → r ∈ near y → y ∉ near x → r ∉ near z →
      let U := plane K x y ⊔ plane K z r
      ∃ t ∉ U, P t ∧ U ≤ near t

def ordinary (K V : Type v) [Field K] [AddCommGroup V] [Module K V] [Finite V]
    (hi : 2 < finrank K V) : Cone K V where
  P _ := True
  near _ := ⊤
  zero := trivial
  scale _ _ := trivial
  add _ _ _ := trivial
  self _ := trivial
  flip _ := trivial
  fresh U d := by
    by_cases h : 2 < finrank K U
    · exact Or.inr ⟨h,fun _ _ _ _ _ => trivial⟩
    obtain ⟨x,n⟩ := outside (U := U) (by omega)
    exact Or.inl ⟨x,n,trivial,le_top⟩
  four _ _ _ _ _ _ _ _ _ _ _ _ n := (n trivial).elim

def polar [Finite K] [Finite V] (O : Model K V) (hi : 7 ≤ finrank K V) : Cone K V where
  P := Singular O
  near x := LinearMap.ker (O.B.right x)
  zero := origin O
  scale h a := h.scale a
  add h k m := h.add k m
  self h := h.1
  flip m := O.B.flip_zero m
  fresh U d := by
    by_cases k : finrank K U ≤ 2
    · obtain ⟨P,p,q⟩ := spare O U (by omega)
      exact Or.inl ⟨P.u,fun n => one_ne_zero (P.vu.symm.trans (q _ n)),⟨P.uu,P.qu⟩,p⟩
    by_cases l : ∀ x ∈ U, Singular O x → ∀ y ∈ U, O.B x y = 0
    · exact Or.inr ⟨by omega,fun x hx e y hy => l x hx e y hy⟩
    push Not at l
    obtain ⟨x,m,s,y,r,b⟩ := l
    have a := radical_bound O.B U m r s.1 b
    obtain ⟨z,o,v,t⟩ := room (U := U) O (by omega)
    exact Or.inl ⟨z,o,v,fun _ u => t _ u⟩
  four x y z r s t h j a b c d p q := by
    letI : FiniteDimensional K V := Module.Finite.of_finite
    let L := plane K x y ⊔ plane K z r
    have size : finrank K L ≤ 4 :=
      (finrank_add_le_finrank_add_finrank _ _).trans
        ((Nat.add_le_add (plane_size K x y) (plane_size K z r)).trans (by decide))
    have rad : (perp O.B L ⊓ L : Submodule K V) = ⊥ :=
      rectangle_radical s t h j a b c d p q
    obtain ⟨w,o,v,f⟩ := room (U := L) O (by rw [rad,finrank_bot]; omega)
    exact ⟨w,o,v,fun _ u => f _ u⟩

abbrev Lines (S : Cone K V) := Point K S.P

structure Vertex (S : Cone K V) (x : V) : Prop where
  good : S.P x
  nz : x ≠ 0

structure Edge (S : Cone K V) (x y : V) : Prop where
  fst : Vertex S x
  snd : Vertex S y
  rel : y ∈ S.near x
  apart : Apart K x y

variable {S : Cone K V} {x y z : V}

theorem Edge.flip (h : Edge S x y) : Edge S y x :=
  ⟨h.snd,h.fst,S.flip h.rel,h.apart.flip h.fst.nz⟩

theorem Edge.sum (h : Edge S x y) : Vertex S (x+y) :=
  ⟨S.add h.fst.good h.snd.good h.rel,h.apart.add.nz⟩

theorem Vertex.scale (h : Vertex S x) {a : K} (n : a ≠ 0) : Vertex S (a • x) :=
  ⟨S.scale h.good a,smul_ne_zero n h.nz⟩

theorem Edge.scale (h : Edge S x y) {a : K} (n : a ≠ 0) : Edge S (a • x) (a • y) :=
  ⟨h.fst.scale n,h.snd.scale n,S.flip ((S.near _).smul_mem a
    (S.flip ((S.near _).smul_mem a h.rel))),out_scale (scale_out h.apart a) n⟩

def Fresh (S : Cone K V) (U : Submodule K V) (z : V) :=
  z ∉ U ∧ S.P z ∧ U ≤ S.near z

theorem Fresh.vertex {U : Submodule K V} (h : Fresh S U z) : Vertex S z :=
  ⟨h.2.1,fun e => h.1 (e.symm ▸ U.zero_mem)⟩

theorem Fresh.edge {U : Submodule K V} (h : Fresh S U z) (v : Vertex S x) (m : x ∈ U) :
    Edge S x z :=
  ⟨v,h.vertex,S.flip (h.2.2 m),fun e => h.1 (((span_singleton_le_iff_mem x U).mpr m) e)⟩

theorem Cone.aux (S : Cone K V) (U : Submodule K V) (d : finrank K U ≤ 2) :
    ∃ z, Fresh S U z :=
  (S.fresh U (by omega)).resolve_right fun h => h.1.not_ge d

end QIso.Supplement.Realization
