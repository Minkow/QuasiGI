import Supplement.OrbitLabels.Action
import Quasigroup.FibreActionCacheCost
import Quasigroup.FibrePinOff

/-!
# Number the orbits using the existing lists

Use the one-coordinate generators away from the marked position.
Number the classes in the order given by the stored list. The
generator tests and key reads have the same local bounds as before.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.OrbitLabels
open Subgroup Equiv Consistency Glue Glue.Active
universe u
open FibreAction
variable {I G H : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
  {π : H →* G}

open Short FibrePin

def numbered {X : Type u} {m : ℕ} (D : FlagScan.Deck X) (le : Nat.card X ≤ m) :
    X ↪ Fin m := by
  letI := D.dec
  let f (x : X) : Fin D.entries.length :=
    ⟨D.entries.idxOf x,List.idxOf_lt_length_iff.mpr (D.all x)⟩
  have h : Function.LeftInverse D.entries.get f := fun _ => List.getElem_idxOf _
  exact (⟨f,h.injective⟩ : X ↪ Fin D.entries.length).trans
    (Fin.castLEEmb ((alphabet_size D).trans_le le))

variable [Fintype I] [∀ i, Finite (T i)] (D : Extension T π) (B : Board H)

theorem generate (i : I) : groupOf (off D i) = other D i := by
  ext g
  rw [off_iff,mem_other]
  exact exists_congr fun _ => and_comm

def index (i : I) := fill B (other D i) (off D i) (generate D i)

theorem lookup (i : I) (y z : B.X) :
    (index D B i).lookup (name B (other D i) y) =
      (index D B i).lookup (name B (other D i) z) ↔
    mark D B i y = mark D B i z := by
  change (index D B i).index.key (name B (other D i) y) =
    (index D B i).index.key (name B (other D i) z) ↔ _
  rw [(index D B i).index.unique.eq_iff]
  exact ⟨fun h => congrArg (fun t => (⟨i,t⟩ : Label D B)) h,
    fun h => eq_of_heq (Sigma.mk.inj h).2⟩

theorem scans (i : I) :
    (index D B i).rows.length = B.degree ∧
    (∀ z, reads (index D B i).rows z ≤ B.degree) ∧
    fillTests B (off D i) ≤ B.degree * (B.degree * tourFee B.degree (off D i).length) :=
  ⟨filled _ _ _ _,lookup_bound _ _ _ _,fill_bound _ _⟩

variable {m : ℕ}

def number (i : I) (room : B.degree ≤ m) : Classes B (other D i) ↪ Fin m :=
  numbered (index D B i).labels ((FibreAction.size B _).trans room)

def pack (room : B.degree ≤ m) : Label D B ↪ I × Fin m where
  toFun z := ⟨z.1,number D B z.1 room z.2⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    obtain rfl : i = j := congrArg Prod.fst e
    have h : a = b := (number D B i room).injective (congrArg Prod.snd e)
    rw [h]

end QIso.Supplement.OrbitLabels
