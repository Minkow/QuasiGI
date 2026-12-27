import Supplement.TableWeight.Conjugation
import Supplement.TableWeight.Linear
import Supplement.SectionCost
import Quasigroup.PrimeBridgeLaw
import Quasigroup.AutRough

/-!
# The primitive group costs at most seven

At most seven logarithms suffice directly from the order.
Above that cutoff, use the centralizer and the simple quotient.
We use the prime-field realization but no classification of the
representation on that space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Equiv Subgroup Clifford Moving
universe u
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 650000

attribute [local instance] PrimeBridge.rep

/-- The index conclusion used in the paper, before the natural
module is identified. -/
theorem primitive_index (out : JointWeight.OuterOrder.{u})
    {V : Type u} [AddCommGroup V] [Finite V] [Nontrivial V]
    {P : Subgroup (AddAut V)} (i : (motion P.subtype ⊤).Irreducible)
    (j : (motion P.subtype ⊤).Primitive) (big : Nat.card V^7 < Nat.card P) :
    ∃ R : Subgroup P, R.Normal ∧ Quasi R ∧ R.index ≤ Nat.card V^3 := by
  obtain ⟨K,_,_,_,⟨A⟩⟩ := Matrix.frame i j
  obtain ⟨R,n,q,c⟩ := A.seventh i j big
  let ρ : P →* Perm V :=
    { toFun := fun g => g.val.toEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact ⟨R,n,q,index_cube R q out ρ
    (fun _ _ h => Subtype.ext (AddEquiv.ext fun x => DFunLike.congr_fun h x)) c⟩

theorem insoluble {G : Type u} [Group G] {m : ℕ} (h : LargeSection G m) :
    ¬ IsSolvable G := by
  intro sol
  obtain ⟨R,_,q,_⟩ := h
  haveI := q.simple
  haveI : IsSolvable (R ⧸ center R) :=
    solvable_of_surjective (QuotientGroup.mk'_surjective (center R))
  obtain ⟨x,y,ne⟩ := PrimeBridge.nonabelian q
  exact ne (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance x y)

variable {w : Weight.{u}}

/-- The primitive case before any assumption on outer groups.
The isomorphism records the prime-field realization. -/
theorem elementary_section
    {E : Type u} [g : Group E] [Finite E] [Nontrivial E] {p : ℕ} (e : Elementary E p)
    {H : Subgroup (MulAut E)} (irr : Irreducible H) (prim : IsEmpty (DirectBlocks H))
    (large : Nat.card E^7 < Nat.card H) :
    ∃ (P : Type u) (_ : Group P) (_ : Finite P) (_ : H ≃* P), LargeSection P (Nat.card E) := by
  letI : Fact p.Prime := ⟨e.prime⟩
  letI : CommGroup E := { g with mul_comm := e.comm }
  letI := PrimeBridge.fieldSpace e
  let Q := plain p H (Additive E) (Additive E)
  letI : Nontrivial Q.X := inferInstanceAs (Nontrivial (Additive E))
  let i := PrimeBridge.identify p H
  have big : Nat.card (Additive E)^7 < Nat.card Q.Marginal :=
    large.trans_eq (Nat.card_congr i.toEquiv)
  have a := marginal_irr (N := ⊤) (Q := Q) (PrimeBridge.irreducible (p := p) irr)
  have b := marginal_prim (N := ⊤) (Q := Q) (PrimeBridge.primitive (p := p) prim)
  obtain ⟨K,_,_,_,⟨A⟩⟩ := Matrix.frame a b
  have sectionR := A.seventh a b big
  exact ⟨Q.Marginal,_,inferInstance,i,sectionR⟩

theorem elementary_price (out : JointWeight.OuterMass.{u})
    {E : Type u} [Group E] [Finite E] [Nontrivial E] {p : ℕ} (e : Elementary E p)
    {H : Subgroup (MulAut E)} (choice : LinearChoice w H) (irr : Irreducible H) (prim : IsEmpty (DirectBlocks H)) :
    w.total H ≤ 7 * bits E := by
  by_cases small : Nat.card H ≤ Nat.card E^7
  · have b : bits H ≤ 7 * bits E := by simpa using PrimeBridge.log_le small
    rcases choice with rfl|⟨rfl,_⟩
    · exact mass_bits.trans b
    exact (plus_bits _).trans b
  obtain ⟨P,_,_,i,sectionR⟩ := elementary_section e irr prim (lt_of_not_ge small)
  have eq : w = weight := choice.resolve_right (fun h => by
    letI : IsSolvable H := h.2.1
    exact insoluble sectionR (solvable_of_surjective (f := i.toMonoidHom) i.surjective))
  subst w
  let σ := ((MulAut.toPerm E).comp H.subtype).comp i.symm.toMonoidHom
  have f : Function.Injective σ := fun x y h => i.symm.injective
    (Subtype.ext (MulEquiv.ext fun t => DFunLike.congr_fun h t))
  have u := large_section_cost out σ f sectionR
  rw [weight.congr i]
  exact u.trans (mul_le_mul_of_nonneg_right (by norm_num) (bits_nonneg E))

theorem small_space {E : Type u} [Group E] [Finite E]
    (H : Subgroup (MulAut E)) (lo : Nat.card E < 16) :
    Nat.card H ≤ Nat.card E^3 := by
  have pos : 0 < Nat.card E := Nat.card_pos
  have l : Nat.log 2 (Nat.card E) < 4 := Nat.log_lt_of_lt_pow pos.ne' lo
  exact (Soluble.aut_rough E H).trans (Nat.pow_le_pow_right pos (by omega))

/-- Four bits of space pay for a two-bit saving at coefficient fifteen
halves. Below that threshold use images of at most three generators. -/
theorem seventh (out : JointWeight.OuterMass.{u}) : LinearPrice w (15/2) := by
  refine ⟨by norm_num,?_⟩
  intro E _ _ _ p H e choice irr prim
  by_cases hi : 16 ≤ Nat.card E
  · have four : 4 ≤ bits E := by
      simpa using Primitive.floor_bits (k := 4) (n := Nat.card E) hi
    linarith only [elementary_price out e choice irr prim,four]
  have a : w.total H ≤ bits H := by
    rcases choice with rfl|⟨rfl,_⟩
    · exact mass_bits
    exact plus_bits H
  have b : bits H ≤ 3 * bits E := by
    simpa using PrimeBridge.log_le (small_space H (lt_of_not_ge hi))
  linarith only [a,b,space_bit E]

theorem linear_margin (out : JointWeight.OuterMass.{u}) (blocks : Priced weight.{u})
    {E : Type u} [Group E] [Finite E] [Nontrivial E] {p : ℕ} (e : Elementary E p)
    (H : Subgroup (MulAut E)) : weight.total H ≤ (15/2) * bits E - 2 :=
  linear_induction blocks (seventh out) e (.inl rfl) (H := H)

end QIso.Supplement.TableWeight
