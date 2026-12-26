import Supplement.Threshold.Input

/-!
# What is needed beyond the internally generated families

For the primitive linear conclusion alone, a single test on abstract
simple groups suffices. Alternatively one can use the sharper bound
on a given module and a local estimate for the small classical groups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving Diagonal
universe v

def ResidualTest : Prop :=
  ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ n, ¬ Factors.Alternating T n) → ¬ SLImage T → ¬ ClassicalFrom 9 T → Threshold.Test T

def LowAutInput : Prop :=
  ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ n, ¬ Factors.Alternating T n) → ¬ SLImage T → ¬ ClassicalFrom 9 T →
    ClassicalFrom 0 T → ¬ Threshold.Test T → Nat.card (MulAut T) ≤ Nat.card T ^ 2

def ResidualBound (p : ℕ) : Prop :=
  ∀ (G D V : Type v) [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] (ρ : G →* AddAut V)
    (q : Quasi G), Function.Injective ρ → (∀ g (c : D) x, ρ g (c • x) = c • ρ g x) →
    Dense ρ D → 40 ≤ finrank D V → (∀ l, ¬ Factors.Alternating (G ⧸ center G) l) →
    ¬ SLImage (G ⧸ center G) → ¬ ClassicalFrom 9 (G ⧸ center G) →
    (letI := q.simple; ¬ Threshold.Test (G ⧸ center G)) →
    Nat.card (MulAut (G ⧸ center G)) * Nat.card Dˣ ≤ Nat.card V ^ 40

theorem ResidualTest.bound (a : ResidualTest.{v}) (p : ℕ) : ResidualBound.{v} p := by
  intro G D V _ _ _ _ _ _ _ _ _ ρ q _ _ _ _ alt sl cl t
  letI := q.simple
  exact (t (a _ (Factors.PrimeBridge.nonabelian q) alt sl cl)).elim

theorem LowAutInput.of_pairs (a : PairInput.{v}) : LowAutInput.{v} :=
  fun G _ _ _ na alt sl cl _ _ => Index.aut_pair (a G na alt sl cl)

theorem LowAutInput.exclude (a : LowAutInput.{v}) {T : Type v} [Group T] [Finite T]
    [IsSimpleGroup T] (na : Nonabelian T) (alt : ∀ n, ¬ Factors.Alternating T n)
    (sl : ¬ SLImage T) (cl : ¬ ClassicalFrom 9 T) (t : ¬ Threshold.Test T) :
    ¬ ClassicalFrom 0 T := by
  intro c
  exact (c.split (a T na alt sl cl c t) na).elim sl
    (fun w => w.elim (fun u => cl (ClassicalFrom.weaken u (by decide))) t)

theorem AutOrderInput.residual {p : ℕ} (a : AutOrderInput.{v} p) (b : LowAutInput.{v}) :
    ResidualBound.{v} p := by
  intro G D V _ _ _ _ _ _ _ _ _ ρ q h l d dim alt sl cl t
  letI := q.simple
  exact a G D V ρ q h l d dim alt (b.exclude (Factors.PrimeBridge.nonabelian q) alt sl cl t) t

theorem SimpleOrderInput.residual (a : SimpleOrderInput.{v}) (b : LowAutInput.{v}) :
    ResidualTest.{v} := by
  intro T _ _ _ na alt sl cl
  by_contra h
  exact h (a T na alt (b.exclude na alt sl cl h))

end QIso.Supplement
