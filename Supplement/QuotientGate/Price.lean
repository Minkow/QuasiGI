import Supplement.QuotientGate.Scan
import Quasigroup.NormalGatePolynomial
import Supplement.JointWeight.Restriction

/-!
# Table reads for a quotient traversal

Use the original price per membership test with the compressed
denominator in place of the empty list at the last step.
The two input compressions are paid once.
-/
set_option autoImplicit false
namespace QIso.Supplement.QuotientGate
open Short Separation Subgroup NormalGate
universe u v
variable {P : Type u} [Group P] {G : Type v} [Group G]
set_option maxHeartbeats 700000

def each (member : P → List P → Bool) (price : P → List P → ℕ)
    (S D T : List P) (b : ℕ) (g : P) :=
  let U := defects T g
  let L := NormalList.compute member S U b
  closureReads member price S U b + roundReads member price S b b L +
    ((residual member S U b).map fun x => price x D).sum

def reads (member : P → List P → Bool) (price : P → List P → ℕ)
    (S D T : List P) (b : ℕ) :=
  let ok := test member S D T b
  let fee := each member price S (select member D) (select member T) b
  let L := (scan member S D T b).1
  selectReads member price D + selectReads member price T +
    (Schreier.fullReads ok fee S (2^(b+1)) +
      selectReads member price (Schreier.raw ok S L))

variable {f : P →* G} {S D T : List P} {b : ℕ} {N J : Subgroup G}
    {member : P → List P → Bool} [Finite P]
    (onto : Function.Surjective f) (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)
    (room : Nat.card P < 2^(b+1)) (gen : groupOf S = ⊤)
    (den : groupOf D = f.ker) (span : groupOf (T.map f) = N) (R : Restriction N J)


variable {price : P → List P → ℕ} {p : ℕ}
    (small : ∀ g L, L.length ≤ b → price g L ≤ p)

include yes room gen small in
theorem individual (d : D.length ≤ b) (t : T.length ≤ b) (g : P) :
    each member price S D T b g ≤ perProbe b S.length p := by
  have w := closure_short yes room gen (defects T g)
  have u := last_short yes room gen b w
  have v : (defects T g).length ≤ b := by simpa only [defects,List.length_map] using t
  refine Nat.add_le_add (Nat.add_le_add ?_ (rounds yes room small gen b w)) ?_
  · exact (closes yes room small S _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ v) _)
  exact (Schreier.charge_map (fun x => small x D d) _).trans (Nat.mul_le_mul_right _ u)

include onto yes room gen den span R small in
theorem cost :
    reads member price S D T b ≤
      (D.length + T.length)*p + perVisit b S.length p J.index := by
  have len (L : List P) := span_short room (Short.short yes L)
  have e := individual yes room gen small (len D) (len T)
  obtain ⟨a,w⟩ := traffic onto yes room gen den span R
  rw [Nat.add_mul]
  refine Nat.add_le_add (Nat.add_le_add (selects yes room small D)
    (selects yes room small T)) (Nat.add_le_add ?_ ?_)
  · exact (Schreier.fullReads_le e _ _ _).trans (Nat.mul_le_mul_right _ a)
  exact (selects yes room small _).trans (Nat.mul_le_mul_right _ w)

variable {X : Type*} [MulAction P X] [Finite X] [DecidableEq X]
  {V : List X} {m t : ℕ} (base : Sims.Base (⊤ : Subgroup P) V) (degree : Nat.card X ≤ m)

include onto gen den span R base degree in
theorem uniform (big : 2 ≤ t) (length : V.length ≤ t) (size : m ≤ t)
    (s : S.length ≤ t) (d : D.length ≤ t) (l : T.length ≤ t) (r : J.index ≤ t) :
    reads (Sims.member V m) (NormalGate.price V m) S D T (Sims.fuel m V.length) ≤ t^32 := by
  let a := Sims.member (G := P) V m
  have ok : ∀ g L, a g L = true ↔ g ∈ groupOf L := Sims.decides degree base
  have cap := price_le (G := P) (b := Sims.fuel m V.length) V m
  refine (cost onto ok (base.room degree) gen den span R cap).trans
    (le_trans ?_ (NormalGate.uniform big (le_refl t) length (le_refl t) size s r))
  have h : D.length + T.length ≤ (t+V.length)*(t+m) := by
    refine (Nat.add_le_add d l).trans ?_
    rw [←Nat.mul_two]
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (big.trans (Nat.le_add_right _ _))
  exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)) _

include onto gen den span base degree in
/-- The subgroup, generators, representatives and costs refer to the same scan.
The automorphism bound determines the index estimate only. -/
theorem restriction [Finite G] [N.Normal] {k : ℕ} (aut : JointWeight.AutBound.{v} k) :
    let a := Sims.member (G := P) V m
    let h := Sims.fuel m V.length
    let L := scan a S D T h
    ∃ J : Subgroup G, Restriction N J ∧
      Real.logb 2 J.index ≤ Factors.xi N * (k + Real.logb 2 (2 + Factors.xi N)) ∧
      groupOf L.2 = J.comap f ∧ groupOf (L.2.map f) = J ∧
      Function.Bijective (fun i : Fin L.1.length => (f (L.1.get i) : G ⧸ J)) ∧
      Schreier.trialCost (test a S D T h) S (2^(h+1)) ≤
        (J.index+1)*(2*S.length*J.index*J.index) ∧
      ∀ t : ℕ, 2 ≤ t → V.length ≤ t → m ≤ t → S.length ≤ t →
        D.length ≤ t → T.length ≤ t → J.index ≤ t →
        reads a (NormalGate.price V m) S D T h ≤ t^32 := by
  obtain ⟨U,ok,index⟩ := JointWeight.by_order aut N
  have fuel := base.room degree
  have valid : ∀ g L, Sims.member (G := P) V m g L = true ↔
      g ∈ groupOf L := Sims.decides degree base
  exact ⟨U,ok,index,(presented onto valid fuel gen den span ok).2.2.1,
    (projected onto valid fuel gen den span ok).2,
    transversal onto valid fuel gen den span ok,
    (traffic onto valid fuel gen den span ok).1,
    fun _ => uniform onto gen den span ok base degree⟩

end QIso.Supplement.QuotientGate
