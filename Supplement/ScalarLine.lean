import Supplement.MatrixUnits

/-!
# A rational copy in common coordinates

A prime-field rank-one operator sees some coordinate of the first
copy. Applying its scalar multiples gives an entire line of the
second copy, up to one common scalar. The stable additive group
containing the line need not be closed under the second field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup
universe u v w t
variable {G : Type u} [Group G] {D V : Type v} [Field D] [AddCommGroup V] [Module D V]
  {K W : Type t} [Field K] [AddCommGroup W] [Module K W]
  {C Z : Type w} [Field C] [Algebra D C] [Algebra K C] [AddCommGroup Z] [Module C Z]
  {ρ : G →* AddAut V} {T : Subgroup (W ≃ₗ[K] W)}
  {α : G →* (Z ≃ₗ[C] Z)} {β : T →* (Z ≃ₗ[C] Z)}
  {A : ScalarChart D V C Z} {B : ScalarChart K W C Z}

theorem RankOneOperators.line (r : RankOneOperators T)
    (A : ScalarChart D V C Z) (b : B.Extends (additive T.subtype) β)
    (st : ∀ g, ∀ z ∈ A.incl.range, β g z ∈ A.incl.range) :
    ∃ (δ : C) (u : W), δ ≠ 0 ∧ u ≠ 0 ∧ ∀ k : K, δ • B.incl (k • u) ∈ A.incl.range := by
  obtain ⟨u,f,nz,onto,op⟩ := r
  have t (k : K) : ∃ L : End C Z,
      (∀ x, L (B.incl x) = B.incl ((k * f x) • u)) ∧
      ∀ z ∈ A.incl.range, L z ∈ A.incl.range := by
    obtain ⟨R,m,h⟩ := op k
    obtain ⟨L,e,q⟩ := B.transfer_additive b A.incl.range st m
    exact ⟨L,fun x => by rw [e,h],q⟩
  choose L e q using t
  let σ (z : Z) := ∑ i, B.ext z i * algebraMap K C (f (B.unit i))
  have eval (k : K) (z : Z) : L k z = σ z • B.incl (k • u) := by
    conv_lhs => rw [←B.expand z]
    unfold σ
    rw [map_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,e,B.scale,B.scale,smul_smul,smul_smul,map_mul]
    congr 1
    ac_rfl
  obtain ⟨x,hx⟩ : ∃ x, σ (A.incl x) ≠ 0 := by
    by_contra! van
    obtain ⟨y,m⟩ := onto 1
    have h : L 1 (B.incl y) = 0 := by
      rw [←A.expand (B.incl y),map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul,eval,van,zero_smul,smul_zero]
    rw [e,m,one_mul,one_smul] at h
    exact nz (B.injective (h.trans (map_zero _).symm))
  refine ⟨_,u,hx,nz,fun k => ?_⟩
  rw [←eval]
  exact q k _ ⟨x,rfl⟩

theorem RankOneOperators.contains (r : RankOneOperators T)
    (A : ScalarChart D V C Z) (b : B.Extends (additive T.subtype) β)
    (st : ∀ g, ∀ z ∈ A.incl.range, β g z ∈ A.incl.range)
    (irr : IrreducibleOver K (additive T.subtype)) :
    ∃ δ : C, δ ≠ 0 ∧ ∀ x : W, δ • B.incl x ∈ A.incl.range := by
  obtain ⟨δ,u,d,n,l⟩ := r.line A b st
  let H := A.incl.range.comap (δ • B.incl)
  let U := interior K H
  have s (g : T) (x : W) (m : x ∈ U) : g.val x ∈ U := by
    intro c
    have v := st g _ (show δ • B.incl (c • x) ∈ A.incl.range from m c)
    rw [map_smul,b] at v
    change δ • B.incl (c • g.val x) ∈ A.incl.range
    rw [←map_smul g.val]
    exact v
  have top : U = ⊤ := by
    apply (irr U s).resolve_left
    intro w
    have y : u ∈ U := l
    rw [w,Submodule.mem_bot] at y
    exact n y
  refine ⟨δ,d,fun x => ?_⟩
  have v : x ∈ U := by rw [top]; trivial
  have h : δ • B.incl ((1 : K) • x) ∈ A.incl.range := v 1
  rwa [one_smul] at h

theorem ScalarChart.scalar_iff (A : ScalarChart D V C Z) [Nontrivial V] (c : C) :
    c ∈ Set.range (algebraMap D C) ↔
      ∀ x : V, ∃ y : V, A.incl y = c • A.incl x := by
  constructor
  · rintro ⟨d,rfl⟩ x
    exact ⟨d • x,A.scale d x⟩
  intro h
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  obtain ⟨i⟩ : Nonempty (Fin A.n) := by
    by_contra e
    exact n (A.base.injective (funext fun j => (e ⟨j⟩).elim))
  obtain ⟨y,b⟩ := h (A.unit i)
  refine ⟨A.base y i,?_⟩
  rw [←A.coords,b,map_smul,Pi.smul_apply,A.coords,A.unit_coord,if_pos rfl,
    map_one,smul_eq_mul,mul_one]

theorem ScalarChart.same_scalars [Nontrivial W] (e : W ≃+ V) {δ : C}
    (n : δ ≠ 0) (h : ∀ x, A.incl (e x) = δ • B.incl x) :
    Set.range (algebraMap D C) = Set.range (algebraMap K C) := by
  letI : Nontrivial V := e.injective.nontrivial
  ext c
  rw [A.scalar_iff,B.scalar_iff]
  constructor
  · intro p x
    obtain ⟨y,k⟩ := p (e x)
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [h,h,smul_comm c] at k
    exact ⟨z,smul_right_injective Z n k⟩
  intro p x
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨z,k⟩ := p y
  exact ⟨e z,by rw [h,h,k,smul_comm]⟩

end QIso.Supplement
