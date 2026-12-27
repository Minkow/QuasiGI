import Supplement.TableWeight.Weight

/-!
# Products with unequal simple factors

The ambient group and the individual factors can belong to different
universes. The split of a set of letters need not have equal blocks.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Diagonal Finset
universe u v w

structure Piece where
  T : Type u
  [group : Group T]
  [finite : Finite T]
  [simple : IsSimpleGroup T]
  nonab : Nonabelian T

attribute [instance] Piece.group Piece.finite Piece.simple

structure Pieces (G : Type v) [Group G] where
  I : Type u
  [count : Fintype I]
  item : I → Piece.{u}
  embed : (∀ i, (item i).T) →* G
  faithful : Function.Injective embed

attribute [instance] Pieces.count

namespace Pieces
variable {G : Type v} [Group G] {H : Type w} [Group H]

def price (R : Pieces G) := ∑ i, value (R.item i).T

def single (A : Piece.{u}) (f : A.T →* G) (hf : Function.Injective f) : Pieces.{u,v} G where
  I := PUnit
  item _ := A
  embed := f.comp (Pi.evalMonoidHom (fun _ : PUnit => A.T) PUnit.unit)
  faithful := by
    intro x y e
    funext i
    cases i
    exact hf e

theorem single_price (A : Piece.{u}) (f : A.T →* G) (hf : Function.Injective f) :
    (single A f hf).price = value A.T := by
  simp [price,single]

def post (A : Pieces.{u,v} G) (f : G →* H) (hf : Function.Injective f) : Pieces.{u,w} H where
  I := A.I
  item := A.item
  embed := f.comp A.embed
  faithful := hf.comp A.faithful

def pair (A : Pieces.{u,v} G) (B : Pieces.{u,w} H) : Pieces.{u,max v w} (G × H) where
  I := A.I ⊕ B.I
  item := Sum.elim A.item B.item
  embed := {
    toFun x := (A.embed (fun i => x (.inl i)), B.embed (fun j => x (.inr j)))
    map_one' := Prod.ext (map_one _) (map_one _)
    map_mul' x y := Prod.ext
      (map_mul A.embed (fun i => x (.inl i)) (fun i => y (.inl i)))
      (map_mul B.embed (fun j => x (.inr j)) (fun j => y (.inr j))) }
  faithful := by
    intro x y e
    have a : (fun i => x (.inl i)) = (fun i => y (.inl i)) := A.faithful (congrArg Prod.fst e)
    have b : (fun j => x (.inr j)) = (fun j => y (.inr j)) := B.faithful (congrArg Prod.snd e)
    funext i
    cases i with
    | inl i => exact congrFun a i
    | inr i => exact congrFun b i

theorem pair_price (A : Pieces.{u,v} G) (B : Pieces.{u,w} H) :
    (A.pair B).price = A.price + B.price := by
  unfold price
  exact Fintype.sum_sum_type (fun i => value ((Sum.elim A.item B.item) i).T)

variable {J : Type u} {T : J → Type v} [∀ i, Group (T i)] (R : ∀ i, Pieces.{u,v} (T i))

abbrev Index := Σ i, (R i).I
abbrev Family (j : Index R) := ((R j.1).item j.2).T

def inclusion : (∀ j : Index R, Family R j) →* (∀ i, T i) where
  toFun x i := (R i).embed (fun k => x ⟨i,k⟩)
  map_one' := funext fun i => map_one (R i).embed
  map_mul' x y := funext fun i => map_mul (R i).embed (fun k => x ⟨i,k⟩) (fun k => y ⟨i,k⟩)

theorem injective : Function.Injective (inclusion R) := by
  intro x y e
  funext j
  obtain ⟨i,k⟩ := j
  have he : (fun k => x ⟨i,k⟩) = (fun k => y ⟨i,k⟩) := (R i).faithful (congrFun e i)
  exact congrFun he k

end Pieces

end QIso.Supplement.TableWeight
