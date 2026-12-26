import Supplement.Inner.Action
import Supplement.ComponentAlgebra

/-!
# Moving components

Choose one representative for each actual destination of a fixed
component. Dividing by that representative leaves a conjugation
inside a central simple algebra.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Socle Diagonal Index Clifford
universe v
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} {A : Frame P K} {f : P →* F} {S : Subgroup F}

theorem to_piece (f : P →* F) (a : Atom S) (i : Component S) (g : P) :
    ∀ x ∈ piece f i, g*x*g⁻¹ ∈ piece f (i.shift (Component.turn a (f g))) := by
  intro x hx
  obtain ⟨u,hu,t⟩ := mem_map.mp (show f x ∈ i.val.map S.subtype from hx)
  apply mem_comap.mpr
  rw [map_mul,map_mul,map_inv,←t]
  exact ⟨Component.turn a (f g) u,mem_map_of_mem _ hu,rfl⟩

theorem of_piece (f : P →* F) (a : Atom S) (i : Component S) (g : P) :
    ∀ x ∈ piece f (i.shift (Component.turn a (f g))), g⁻¹*x*g ∈ piece f i := by
  intro x hx
  obtain ⟨v,hv,t⟩ := mem_map.mp
    (show f x ∈ (i.shift (Component.turn a (f g))).val.map S.subtype from hx)
  obtain ⟨w,hw,rfl⟩ := mem_map.mp
    (show v ∈ i.val.map (Component.turn a (f g)).toMonoidHom from hv)
  change f g * w.val * (f g)⁻¹ = f x at t
  apply mem_comap.mpr
  rw [map_mul,map_mul,map_inv,←t]
  exact ⟨w,hw,by change w.val = _; group⟩

namespace Projection
variable (B : Projection A f) [Finite K] [Finite V] [Nontrivial V]
  (irr : (motion P.subtype ⊤).Irreducible) (prim : (motion P.subtype ⊤).Primitive)
  (a : Atom S) (na : Nonabelian S) (sub : S.comap f ≤ A.H)
include B irr prim a na sub

theorem piece_labels {Y : Subgroup P} (le : Y ≤ A.H) (i b : Component S) :
    ∃ c : Y → Component S × Fin (Nat.card K ^ A.width (piece f b)),
      ∀ x y, c x = c y → ∀ t ∈ piece f i, x.val*t*x.val⁻¹ = y.val*t*y.val⁻¹ := by
  let label (x : Y) := i.shift (Component.turn a (f x.val))
  choose r hr using fun t : Set.range label => t.property
  let w (x : Y) := r ⟨_,x,rfl⟩
  have u (x : Y) : label (w x) = label x := hr ⟨_,x,rfl⟩
  have k (x : Y) : stabilizes (piece f i) ((w x).val⁻¹*x.val) := by
    intro t ht
    have v : x.val*t*x.val⁻¹ ∈ piece f (label (w x)) := by
      rw [u]
      exact to_piece f a i x.val t ht
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using
      of_piece f a i (w x).val _ v
  have d := B.piece_factor a na sub i
  obtain ⟨c,l⟩ := A.labels ((piece_le f i).trans sub)
    (d.simple (A.simple irr prim _ (a.normal.comap f))) (d.central (A.central _ (a.normal.comap f)))
    _ (B.piece_width a na i b) (fun x => (w x).val⁻¹*x.val)
    (fun x => le (Y.mul_mem (Y.inv_mem (w x).property) x.property)) k
  refine ⟨fun x => (label x,c x),fun x y eq t ht => ?_⟩
  have e : w x = w y := congrArg r (Subtype.ext (congrArg Prod.fst eq))
  have v := l x y (congrArg Prod.snd eq) t ht
  rw [e,mul_inv_rev,inv_inv,mul_inv_rev,inv_inv] at v
  simp only [mul_assoc] at v ⊢
  have t' := mul_left_cancel v
  simp only [←mul_assoc] at t' ⊢
  exact mul_right_cancel t'

end Projection

end QIso.Supplement.Matrix.Frame
