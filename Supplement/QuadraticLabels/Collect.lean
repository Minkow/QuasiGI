import Supplement.QuadraticLabels.Moves

/-!
# Combining moves with disjoint active coordinates

Each move fixes a common pair of lines and a common family of
coordinates. Its correction may use any elements fixed by every
such move. There is no requirement that the conjugators commute.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.QuadraticLabels
open Amplification Index Multiplicative
universe v t u w
variable {I : Type u} {F A G : Type v} [Field F] [AddCommGroup A] [Group G]
  {ι : Multiplicative A →* G} {Z : Type t} [CommGroup Z]
  {χ ψ : Multiplicative A →* Z}

structure Keeps (L Y : F →+ A) (S : I → F →+ A) (f : A →+ A) : Prop where
  line : ∀ x, f (L x) = L x
  anchor : ∀ x, f (Y x) = Y x
  rest : ∀ i x, f (S i x) = S i x

structure Single (ι : Multiplicative A →* G) (L Y : F →+ A)
    (S T : I → F →+ A) (i : I) (f : A →+ A) : Prop extends Keeps L Y S f where
  acts : Acts ι f
  away : ∀ j, j ≠ i → ∀ x, f (T j x) = T j x

theorem collect {L Y : F →+ A} {S T : I → F →+ A} (R : I → F → A)
    (fixed : ∀ f, Keeps L Y S f → ∀ i x, f (R i x) = R i x)
    (step : ∀ i, ∃ f, Single ι L Y S T i f ∧ ∀ x, f (T i x) = T i x + R i x)
    (s : Finset I) :
    ∃ g, Acts ι g ∧ Keeps L Y S g ∧ (∀ i ∈ s, ∀ x, g (T i x) = T i x + R i x) ∧
      ∀ i ∉ s, ∀ x, g (T i x) = T i x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨AddMonoidHom.id _,⟨1,fun x => ?_⟩,⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,
      by simp,fun _ _ _ => rfl⟩
    rw [map_one]
    rfl
  | @insert i s n ih =>
    obtain ⟨g,m,h,a,b⟩ := ih
    obtain ⟨f,t,p⟩ := step i
    refine ⟨g.comp f,Motion.compose m t.acts,⟨?_,?_,?_⟩,?_,?_⟩
    · intro x
      rw [AddMonoidHom.comp_apply,t.line,h.line]
    · intro x
      rw [AddMonoidHom.comp_apply,t.anchor,h.anchor]
    · intro j x
      rw [AddMonoidHom.comp_apply,t.rest,h.rest]
    · intro j k x
      rw [AddMonoidHom.comp_apply]
      rcases Finset.mem_insert.mp k with rfl|l
      · rw [p,map_add,b _ n,fixed _ h]
      rw [t.away _ (by rintro rfl; contradiction),a j l]
    intro j k x
    rw [Finset.mem_insert,not_or] at k
    rw [AddMonoidHom.comp_apply,t.away _ k.1,b j k.2]

theorem simultaneous [Finite I] {L Y : F →+ A} {S T : I → F →+ A} (R : I → F → A)
    (fixed : ∀ f, Keeps L Y S f → ∀ i x, f (R i x) = R i x)
    (step : ∀ i, ∃ f, Single ι L Y S T i f ∧ ∀ x, f (T i x) = T i x + R i x) :
    ∃ g, Acts ι g ∧ Keeps L Y S g ∧ ∀ i x, g (T i x) = T i x + R i x := by
  letI := Fintype.ofFinite I
  obtain ⟨g,m,h,a,_⟩ := collect R fixed step Finset.univ
  exact ⟨g,m,h,fun i => a i (Finset.mem_univ i)⟩

end QIso.Supplement.QuadraticLabels
