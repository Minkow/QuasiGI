import Supplement.TwoLengths.Labels
import Supplement.RootSystem.Chambers
import Supplement.MixedPair.Conclusion

/-!
# Two long and two short simple fields

The simple pairs at A and B are defined over the first
field. The second field occurs at C and D. They may coincide.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node

def At (F K : Type v) : Node → Type v
  | A | B => F
  | C | D => K

variable {F K G : Type v} [Field F] [Field K] [Group G]

instance field (i : Node) : Field (At F K i) :=
  match i with
  | A | B => inferInstanceAs (Field F)
  | C | D => inferInstanceAs (Field K)

instance finiteAt [Finite F] [Finite K] (i : Node) : Finite (At F K i) := by
  cases i
  · exact inferInstanceAs (Finite F)
  · exact inferInstanceAs (Finite F)
  · exact inferInstanceAs (Finite K)
  exact inferInstanceAs (Finite K)

instance charAt (p : ℕ) [CharP F p] [CharP K p] (i : Node) : CharP (At F K i) p := by
  cases i
  · exact inferInstanceAs (CharP F p)
  · exact inferInstanceAs (CharP F p)
  · exact inferInstanceAs (CharP K p)
  exact inferInstanceAs (CharP K p)

abbrev Frame (F K G : Type v) [Field F] [Field K] [Group G] :=
  Panels.Frame Node (At F K) G

def axes (P : Frame F K G) : MixedPair.Axes F K G :=
  ⟨P.axis A,P.axis B,P.axis C,P.axis D⟩

def Multipliers (P : Frame F K G) :=
  ∀ i (a : (At F K i)ˣ) j, ∃ b : (At F K j)ˣ, Weight (P.axis j) ((P.axis i).scale a) b

variable {P : Frame F K G}

theorem simple_product (F K : Type v) :
    (∏ i, Nat.card (At F K i)) = (Nat.card F)^2 * (Nat.card K)^2 := by
  rw [Node.product,sq,sq,mul_assoc]
  rfl

theorem weights {g : G} {a b : Fˣ} {c d : Kˣ} (t : (axes P).Labels g a b c d) (i : Node) :
    ∃ z : (At F K i)ˣ, Weight (P.axis i) g z := by
  cases i
  · exact ⟨a,t.one⟩
  · exact ⟨b,t.two⟩
  · exact ⟨c,t.three⟩
  exact ⟨d,t.four⟩

theorem multipliers {j : Fˣ → Kˣ} {N : Kˣ → Fˣ} (c : (axes P).Cartan j N) :
    Multipliers P := by
  intro i
  cases i
  · exact fun a => weights (c.one a)
  · exact fun a => weights (c.two a)
  · exact fun a => weights (c.three a)
  exact fun a => weights (c.four a)

end QIso.Supplement.TwoLengths
