import Supplement.Shears.Direction
import Supplement.Amplification.Motion
import Supplement.SmallDegree.Prime

/-!
# Transport from a single point stabilizer

Take a character separating the first nonzero element of the
axis from a stabilizer. Each conjugate is trivial on another
point stabilizer, preserving the support condition.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Shears
open Equiv Subgroup MulAction Index
universe v w u t

variable {G F A V : Type v} [Group G] [Field F] [AddCommGroup A]
  {ι : Multiplicative A →* G}
  {X : Type w} (ρ : G →* Perm X) {Z : Type t} [CommGroup Z]

abbrev Values (p : ℕ) := Multiplicative (ZMod p)

theorem prime (p : ℕ) [hp : Fact p.Prime] : PrimeLine (Values p) :=
  SmallDegree.prime_line (K := ZMod p)
    (by rw [Nat.card_eq_fintype_card,ZMod.card]; exact hp.out)

theorem separate {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    (P : Subgroup (Multiplicative V)) (u : V) (n : Multiplicative.ofAdd u ∉ P) :
    ∃ χ : Multiplicative V →* Values p, χ (Multiplicative.ofAdd u) ≠ 1 ∧ P ≤ χ.ker := by
  let L := (Subgroup.toAddSubgroup' P).toZModSubmodule p
  have h : u ∉ L := n
  obtain ⟨f,b,t⟩ := L.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨AddMonoidHom.toMultiplicative f.toAddMonoidHom,b,?_⟩
  intro z m
  have k := Submodule.mem_map_of_mem (f := f) (show z.toAdd ∈ L from m)
  rw [t,Submodule.mem_bot] at k
  exact k

abbrev action (ι : Multiplicative A →* G) (ρ : G →* Perm X) : MulAction (Multiplicative A) X :=
  MulAction.compHom X (ρ.comp ι)

abbrev Observed (ι : Multiplicative A →* G) (ρ : G →* Perm X) (Z : Type t) [CommGroup Z] :=
  letI := action ι ρ
  Support (Multiplicative A) X Z

theorem detect {J : Type v} [Group J] {j : J →* Multiplicative A} {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) A] (i : Function.Injective ρ)
    {y : J} (n : ι (j y) ≠ 1) : ∃ χ : Observed ι ρ (Values p), χ.val.comp j ≠ 1 := by
  letI := action ι ρ
  have l : ∃ x : X, ρ (ι (j y)) x ≠ x := by
    by_contra! h
    have k : ρ (ι (j y)) = 1 := Equiv.ext h
    exact n (i (k.trans (map_one ρ).symm))
  obtain ⟨x,b⟩ := l
  obtain ⟨χ,t,r⟩ := separate (p := p) (stabilizer (Multiplicative A) x) (j y).toAdd
    (fun h => b h)
  exact ⟨⟨χ,x,r⟩,fun h => t (DFunLike.congr_fun h y)⟩

namespace Direction
variable (D : Direction ι F V)

theorem detects (p : ℕ) [Fact p.Prime] [Module (ZMod p) A] (i : Function.Injective ρ) :
    ∃ χ : Observed ι ρ (Values p), χ.val.comp D.line ≠ 1 :=
  detect ρ i (j := D.line) (y := Multiplicative.ofAdd 1) D.nonzero

variable {ρ}

theorem reach (χ : Multiplicative A →* Z) (a : Fˣ) (t : V) :
    Amplification.Reach ι χ (D.pull χ a t) := by
  obtain ⟨g,b⟩ := D.conjugate a t
  exact ⟨AddMonoidHom.toMultiplicative (D.move a t),⟨g,fun y => b y.toAdd⟩,rfl⟩

def transport (χ : Observed ι ρ Z) (a : Fˣ) (t : V) : Observed ι ρ Z :=
  ⟨D.pull χ.val a t,(D.reach χ.val a t).support (ρ := ρ) χ.property⟩

@[simp] theorem transported (χ : Observed ι ρ Z) (a : Fˣ) (t : V) :
    (D.transport χ a t).val = D.pull χ.val a t := rfl

end Direction

end QIso.Supplement.Shears
