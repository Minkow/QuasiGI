import Supplement.TableWeight.Conjugation
import Supplement.TableWeight.Linear
import Supplement.SectionCost
import Quasigroup.PrimeBridgeLaw
import Quasigroup.AutRough

/-!
# The primitive group costs at most four

At most four logarithms suffice directly from the order.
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
    (j : (motion P.subtype ⊤).Primitive) (big : Nat.card V^4 < 4 * Nat.card P) :
    ∃ (R : Subgroup P) (_ : R.Normal) (_ : Quasi R) (_ : Nontrivial (R ⧸ center R)),
      R.index * Overlap.leastIndex (R ⧸ center R) ≤ Nat.card V^2 := by
  obtain ⟨K,_,_,_,⟨A⟩⟩ := Matrix.frame i j
  obtain ⟨R,n,q,c⟩ := A.quarter i j big
  letI := q.simple
  have ir : (motion P.subtype R).Irreducible := fun U h => i U h
  have pr : (motion P.subtype R).Primitive := fun I ins U non b perm => j I U b perm
  have room := copy_degree R q P.subtype_injective ir pr c
  exact ⟨R,n,q,inferInstance,index_square R q out room⟩

theorem insoluble {G : Type u} [Group G] {m : ℕ} (h : SectionAt G m) :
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
    (large : Nat.card E^4 < 4 * Nat.card H) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Finite V) (_ : Nontrivial V)
      (P : Subgroup (AddAut V)) (_ : H ≃* P),
      Nat.card V = Nat.card E ∧ SectionAt P (Nat.card E) ∧
        ∀ (R : Subgroup P) [R.Normal],
          (motion P.subtype R).Irreducible ∧ (motion P.subtype R).Primitive := by
  letI : Fact p.Prime := ⟨e.prime⟩
  letI : CommGroup E := { g with mul_comm := e.comm }
  letI := PrimeBridge.fieldSpace e
  let Q := plain p H (Additive E) (Additive E)
  letI : Nontrivial Q.X := inferInstanceAs (Nontrivial (Additive E))
  let i := PrimeBridge.identify p H
  have big : Nat.card (Additive E)^4 < 4 * Nat.card Q.Marginal :=
    large.trans_eq (congrArg (4 * ·) (Nat.card_congr i.toEquiv))
  have a := marginal_irr (N := ⊤) (Q := Q) (PrimeBridge.irreducible (p := p) irr)
  have b := marginal_prim (N := ⊤) (Q := Q) (PrimeBridge.primitive (p := p) prim)
  obtain ⟨K,_,_,_,⟨A⟩⟩ := Matrix.frame a b
  have sectionR := A.quarter a b big
  exact ⟨Q.X,_,inferInstance,inferInstance,Q.Marginal,i,rfl,sectionR,fun R _ =>
    ⟨marginal_irr (Q := Q) (PrimeBridge.irreducible (p := p) irr),
     marginal_prim (Q := Q) (PrimeBridge.primitive (p := p) prim)⟩⟩

theorem elementary_price (out : JointWeight.OuterMass.{u})
    {E : Type u} [Group E] [Finite E] [Nontrivial E] {p : ℕ} (e : Elementary E p)
    {H : Subgroup (MulAut E)} (choice : LinearChoice w H) (irr : Irreducible H) (prim : IsEmpty (DirectBlocks H)) :
    w.total H ≤ 4 * bits E := by
  by_cases small : Nat.card H ≤ Nat.card E^4
  · have b : bits H ≤ 4 * bits E := by simpa using PrimeBridge.log_le small
    rcases choice with rfl|⟨rfl,_⟩
    · exact mass_bits.trans b
    exact (plus_bits _).trans b
  obtain ⟨V,_,_,_,P,i,equal,sectionR,action⟩ := elementary_section e irr prim (by omega)
  have eq : w = weight := choice.resolve_right (fun h => by
    letI : IsSolvable H := h.2.1
    exact insoluble sectionR (solvable_of_surjective (f := i.toMonoidHom) i.surjective))
  subst w
  obtain ⟨R,n,q,c⟩ := sectionR
  haveI := q.simple
  obtain ⟨a,b⟩ := action R
  have cap : Nat.card (centralizer (R : Set P)) ≤ Nat.card V := equal.symm ▸ c
  have joint := copy_degree R q P.subtype_injective a b cap
  rw [equal] at joint
  rw [weight.congr i]
  exact large_section_cost R out q joint

theorem small_space {E : Type u} [Group E] [Finite E]
    (H : Subgroup (MulAut E)) (lo : Nat.card E < 16) :
    Nat.card H ≤ Nat.card E^3 := by
  have pos : 0 < Nat.card E := Nat.card_pos
  have l : Nat.log 2 (Nat.card E) < 4 := Nat.log_lt_of_lt_pow pos.ne' lo
  exact (Soluble.aut_rough E H).trans (Nat.pow_le_pow_right pos (by omega))

theorem tiny_space {E : Type u} [Group E] [Finite E]
    (H : Subgroup (MulAut E)) (lo : Nat.card E < 4) :
    Nat.card H ≤ Nat.card E := by
  have pos : 0 < Nat.card E := Nat.card_pos
  have l : Nat.log 2 (Nat.card E) < 2 := Nat.log_lt_of_lt_pow pos.ne' lo
  exact (Soluble.aut_rough E H).trans ((Nat.pow_le_pow_right pos
    (show Nat.log 2 (Nat.card E) ≤ 1 by omega)).trans_eq (pow_one _))

/-- The fourth-power estimate leaves two bits to pay for permutation
of blocks once |E| ≥ 16. Below that size use the images of at most
three generators, or a single generator when |E| < 4. -/
theorem fourth (out : JointWeight.OuterMass.{u}) : LinearPrice w (9/2) := by
  refine ⟨le_rfl,?_⟩
  intro E _ _ _ p H e choice irr prim
  by_cases hi : 16 ≤ Nat.card E
  · have four : 4 ≤ bits E := by
      simpa using Primitive.floor_bits (k := 4) (n := Nat.card E) hi
    linarith only [elementary_price out e choice irr prim,four]
  have a : w.total H ≤ bits H := by
    rcases choice with rfl|⟨rfl,_⟩
    · exact mass_bits
    exact plus_bits H
  by_cases mid : 4 ≤ Nat.card E
  · have two : 2 ≤ bits E := by
      simpa using Primitive.floor_bits (k := 2) (n := Nat.card E) mid
    have b : bits H ≤ 3 * bits E := by
      simpa using PrimeBridge.log_le (small_space H (lt_of_not_ge hi))
    linarith only [a,b,two]
  have b : bits H ≤ bits E := Primitive.monotone Nat.card_pos (tiny_space H (lt_of_not_ge mid))
  linarith only [a,b,space_bit E]

theorem linear_margin (out : JointWeight.OuterMass.{u}) (blocks : Priced weight.{u})
    {E : Type u} [Group E] [Finite E] [Nontrivial E] {p : ℕ} (e : Elementary E p)
    (H : Subgroup (MulAut E)) : weight.total H ≤ (9/2) * bits E - 2 :=
  linear_induction blocks (fourth out) e (.inl rfl) (H := H)

end QIso.Supplement.TableWeight
