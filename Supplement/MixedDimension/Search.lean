import Quasigroup.SearchSchedule
import Supplement.MixedDimension.Chief

/-!
# The centralizer search on the current soluble image
-/

/-!
## Dimension of a terminal soluble action

At the stop test the commutator labels give a direct sum in the
additive endomorphism space. Count each nonzero summand over the
prime field, even when the chosen size bound is a rounded binary log.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MixedDimension
open Soluble Soluble.Linear Soluble.Search Cross Subgroup
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M}
    {p a b N : ℕ} {R : Subgroup Q}

def dim (p : ℕ) (M : Type*) : ℕ := Nat.log p (Nat.card M)

variable [Fact p.Prime] [Finite M]

theorem dim_eq [Module (ZMod p) M] : dim p M = Module.finrank (ZMod p) M := by
  unfold dim
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,
    Nat.log_pow (Fact.out (p := p.Prime)).one_lt]

theorem size_eq [Module (ZMod p) M] : Nat.card M = p ^ dim p M := by
  rw [dim_eq (p := p),Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]

theorem card (tor : ∀ x : M, p • x = 0) : Nat.card M = p ^ dim p M := by
  letI : Module (ZMod p) M := AddCommGroup.zmodModule tor
  exact size_eq

theorem pos [Nontrivial M] (tor : ∀ x : M, p • x = 0) : 0 < dim p M := by
  apply Nat.pos_of_ne_zero
  intro eq
  have gt : 1 < Nat.card M := Finite.one_lt_card
  rw [card tor,eq,pow_zero] at gt
  exact lt_irrefl _ gt

theorem separated {I : Type r} [Finite I] {L : I → AddSubgroup M}
    (tor : ∀ x : M, p • x = 0) (s : Separates L)
    (nz : ∀ i, L i ≠ ⊥) : p^Nat.card I ≤ Nat.card M := by
  letI := Fintype.ofFinite I
  apply le_trans _ (Nat.card_le_card_of_injective _ s.injective)
  rw [Nat.card_pi,Nat.card_eq_fintype_card (α := I),←Finset.card_univ,←Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  haveI := (L i).nontrivial_iff_ne_bot.mpr (nz i)
  have sub : ∀ x : L i, p • x = 0 := fun x => Subtype.ext (tor x.val)
  rw [card sub]
  exact Nat.le_self_pow (pos sub).ne' _

theorem end_rank [Module (ZMod p) M] :
    Nat.card (AddMonoid.End M) = p ^ (dim p M * dim p M) := by
  have eq : AddMonoid.End M ≃ (M →ₗ[ZMod p] M) :=
    (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
  rw [dim_eq (p := p),Nat.card_congr eq,Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_zmod,Module.finrank_linearMap]

theorem end_size (tor : ∀ x : M, p • x = 0) :
    Nat.card (AddMonoid.End M) = p ^ (dim p M * dim p M) := by
  letI : Module (ZMod p) M := AddCommGroup.zmodModule tor
  exact end_rank

variable [Nontrivial M] [Finite Q]
variable {J : Type r} [Group J] {s : Source J G b} {T : List J}

/-- The old stage certificate supplies the subgroup, the actual
stop test and centrality. Only the numerical invariant is new. -/
theorem stopped (d : Stage s π R T) (pay : Quartic R)
    (sur : Function.Surjective π) (free : FreeOn ρ π.ker) (test : G → Bool)
    (ok : ∀ g, test g = true ↔ g ∈ π.ker) (halt : s.dark test T = true)
    (tor : ∀ x : M, p • x = 0) :
    Nat.card Q ≤ dim p M ^ 10 := by
  have cen : cent (R.comap π) ≤ π.ker := by
    rw [←d.image,←Subgroup.map_eq_bot_iff]
    exact (s.dark_iff test ok _).mp halt
  have comm : ∀ t : cent R, ∀ x ∈ R.comap π, π x * t.val = t.val * π x :=
    fun t x h => mem_centralizer_iff.mp t.property _ h
  have sep := distinguish (commuting d.self)
    (fun x z => mem_centralizer_iff.mp (cent_flip d.inside z.property) _ x.property)
    free _ (label_inj π rfl sur (cent R) comm (inf_le_left.trans cen))
  letI := finite_end M
  have et : ∀ f : AddMonoid.End M, p • f = 0 := by
    intro f
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.nsmul_apply]
    exact tor _
  have bound : Nat.card (cent R) ≤ dim p M * dim p M := by
    apply (Nat.pow_le_pow_iff_right (Fact.out (p := p.Prime)).one_lt).mp
    rw [← end_size tor]
    apply separated et sep
    intro t zero
    have h := matrix (B := R.comap π) π rfl sur (cent R) comm ρ t
    rw [zero,AddSubgroup.mem_bot] at h
    obtain ⟨x,ne⟩ := exists_ne (0 : M)
    apply ne
    simpa only [h,AddMonoidHom.zero_apply] using (act_cancel ρ (lift π sur _ t) x).symm
  have le := (Subgroup.card_le_of_le d.paid.comm).trans bound
  have paid := Nat.mul_le_mul pay bound
  rw [index_mul_card] at paid
  exact paid.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 4)).trans_eq (by ring))

end QIso.Supplement.MixedDimension

end

/-!
## Repricing the existing centralizer search

Follow the same events on the same lists. At every nonabelian cut,
carry the stronger estimate on the product of chief factors in
parallel with the original stage invariant. Only an actual stop
event can use the terminal estimate.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MixedDimension
open Soluble Soluble.Linear Soluble.Search Cross Subgroup
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M}
    {p a b N : ℕ} {R : Subgroup Q}

open Short Schreier
variable {J : Type r} [Group J] {s : Source J G b} {T V : List J}
    [Finite J] [Finite G] [Finite M] [Nontrivial M] [Fact p.Prime]

section
variable [Finite Q] [IsSolvable Q]

theorem pass (d : Stage s π R T) (pay : Quartic R) (rep : s.image V = π.ker)
    (sur : Function.Surjective π) (size : Cross.Small M p a)
    (free : FreeOn ρ π.ker) (bound : Nat.card π.ker ≤ N)
    (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ π.ker)
    (k : ℕ) (room : Nat.card (groupOf T) < 2^k)
    (halt : s.pass test N a V k T = none) : Nat.card Q ≤ dim p M ^ 10 := by
  induction k generalizing R T with
  | zero => exact False.elim ((not_lt_of_ge (Nat.card_pos (α := groupOf T))) room)
  | succ k ih =>
    by_cases h : s.dark test T = true
    · exact stopped d pay sur free test ok h size.kills
    rw [Source.pass,Source.event,if_neg h] at halt
    let S := s.candidate test V T
    let Y := s.central N S S
    have c : Candidate s π R S := d.candidate rep test ok h
    dsimp only at halt
    by_cases t : s.dark test Y = true
    · rw [if_pos t] at halt
      let W := s.chooseList test a V S
      have y : s.image Y = middle (s.image S) := s.computes_middle bound c.ab
      have z : middle (s.image S) ≤ π.ker := y.ge.trans ((s.dark_le ok Y).mp t)
      have w : Chosen s π R W N a := c.chosen rep sur size free bound test ok z
      by_cases good : s.abelianTest W = true
      · rw [if_pos good] at halt
        contradiction
      rw [if_neg good] at halt
      have bad := mt (s.abelianTest_iff _).mpr good
      have next : Quartic (R ⊔ (s.image W).map π) :=
        pay.add d.paid.normal w.atom (w.fresh bad)
      rw [pow_succ'] at room
      exact ih (advance d w sur bad) next
        (Nat.lt_of_mul_lt_mul_left ((Short.doubles (decrease d w bad)).trans_lt room)) halt
    rw [if_neg t] at halt
    contradiction

end

variable [IsSolvable G]

theorem terminal (f : Free s ρ V) (size : Cross.Small M p a) (cycle : Powers ρ N)
    (stop : s.round V N a = none) : Nat.card G ≤ dim p M ^ 10 * N := by
  letI := f.normal
  let π := QuotientGroup.mk' (s.image V)
  have eq : s.image V = π.ker := (QuotientGroup.ker_mk' _).symm
  have low := free_size f cycle
  have q : Nat.card π.ker ≤ N := eq ▸ low
  have mem : ∀ x, s.memberOf V N x = true ↔ x ∈ π.ker := by
    intro x
    rw [s.memberOf_iff low,←eq]
  have d := start_stage eq (by rw [←eq]; exact f.ab) q
  rw [(s.image V).card_eq_card_quotient_mul_card_subgroup]
  exact Nat.mul_le_mul (pass d (Quartic.initial _) eq (QuotientGroup.mk'_surjective _) size
    (ρ := ρ) (by rw [←eq]; exact f.action) q _ mem _
    ((Subgroup.card_le_card_group _).trans_lt s.room) stop) low

end QIso.Supplement.MixedDimension

end

/-!
## The last branch of the original schedule

The order bound concerns the answer of the existing search,
including its restarts, with precisely the same scan log.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MixedDimension
open Soluble Soluble.Linear Soluble.Search Cross Subgroup
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M}
    {p a b N : ℕ} {R : Subgroup Q}

open Short Schreier
variable {J : Type r} [Group J] {s : Source J G b} {T V : List J}
    [Finite J] [Finite G] [Finite M] [Nontrivial M] [Fact p.Prime]

variable [IsSolvable G]

def Limit (p : ℕ) : Answer ρ N a → Prop
  | .cut .. | .blocks .. => True
  | .small _ => Nat.card G ≤ dim p M ^ 10 * N

private theorem castRound {X Y : Type*} {x y : X}
    (f : x = y → Y) (h : y = x) (r : x = x) :
    Eq.rec (motive := fun z _ => x = z → Y) f h r = f h.symm := by
  cases h
  rfl

private theorem roundCases {X Y : Type*} (pred : Y → Prop) (x : Option X)
    (no : x = none → Y) (yes : ∀ z, x = some z → Y)
    (hn : ∀ e, pred (no e)) (hy : ∀ z e, pred (yes z e)) :
    pred (Option.rec (motive := fun y => x = y → Y) no yes x rfl) := by
  cases x with
  | none => exact hn rfl
  | some z => exact hy z rfl

variable (faith : Function.Injective ρ) (size : Cross.Small M p a) (cycle : Powers ρ N)

theorem restarts (k : ℕ) (f : Free s ρ V) (room : N < 2^k * Nat.card (s.image V)) :
    Limit p (repeatPass faith size cycle k V f room).answer := by
  induction k generalizing V with
  | zero =>
    rw [pow_zero,one_mul] at room
    exact (room.not_ge (free_size f cycle)).elim
  | succ k ih =>
    rw [repeatPass]
    simp only [Nat.recAux]
    apply roundCases (fun z : Run s ρ N a (k+1) => Limit p z.answer) (s.round V N a)
    · intro e
      rw [castRound]
      exact terminal f size cycle e
    intro W e
    rw [castRound]
    split
    · simp only [answer_of_atom]
      split <;> trivial
    exact ih _ _

theorem schedule (s : Source J G b) : Limit p (search faith size cycle s).answer :=
  restarts faith size cycle _ _ _

end QIso.Supplement.MixedDimension

end
