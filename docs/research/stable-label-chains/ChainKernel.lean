import Target
import Mathlib

namespace ChainKernel

/-- A finite digraph with strictly descending ranks has a stable, directly
absorbing set. The input subset specifies the induced subgraph. -/
theorem ranked_kernel {V : Type} [DecidableEq V] (D : Digraph V) (rank : V → ℕ)
    (A : Finset V)
    (decreases : ∀ x ∈ A, ∀ y ∈ A, D.Adj x y → rank y < rank x) :
    ∃ K ⊆ A, StableVertices D (K : Set V) ∧
      ∀ x ∈ A, x ∈ K ∨ ∃ y ∈ K, D.Adj x y := by
  classical
  induction A using Finset.strongInductionOn
  rename_i A ih
  by_cases empty : A.Nonempty
  · obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image A rank empty
    let B := A.filter fun z => z ≠ v ∧ ¬ D.Adj z v
    have hBA : B ⊆ A := Finset.filter_subset _ _
    have hB : B ⊂ A :=
      (Finset.ssubset_iff_subset_ne).mpr ⟨hBA,fun eq => by
        have hvB : v ∈ B := eq ▸ hv
        simp [B] at hvB⟩
    obtain ⟨K,hKB,hK,covers⟩ := ih B hB
      (fun x hx y hy e => decreases x (hBA hx) y (hBA hy) e)
    refine ⟨insert v K,Finset.insert_subset hv (hKB.trans hBA),?_,?_⟩
    · intro x hx y hy ne e
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        rcases Finset.mem_insert.mp hy with hy | hy
        · exact ne hy.symm
        · exact (not_lt_of_ge (hmin y (hBA (hKB hy))))
            (decreases v hv y (hBA (hKB hy)) e)
      · rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          exact (Finset.mem_filter.mp (hKB hx)).2.2 e
        · exact hK x hx y hy ne e
    · intro x hx
      by_cases h : x = v
      · subst x
        exact Or.inl (Finset.mem_insert_self _ _)
      by_cases e : D.Adj x v
      · exact Or.inr ⟨v,Finset.mem_insert_self _ _,e⟩
      have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx,h,e⟩
      rcases covers x hxB with h | ⟨y,hy,hyadj⟩
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr ⟨y,Finset.mem_insert_of_mem hy,hyadj⟩
  · have hA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp empty
    subst A
    exact ⟨∅,by simp,by simp [StableVertices],by simp⟩

/-- A chain of outgoing palette labels admits direct absorption by a
stable set when no two consecutive arcs have the same color. -/
theorem kernel_on_label_chain {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k : ℕ} (color : V → V → Fin k)
    (noRepeat : ∀ x y z, D.Adj x y → D.Adj y z → color x y ≠ color y z)
    (A : Finset V)
    (labels : V → Finset (Fin k))
    (label : ∀ x i, i ∈ labels x ↔ ∃ y, D.Adj x y ∧ color x y = i)
    (chain : ∀ x ∈ A, ∀ y ∈ A, labels x ⊆ labels y ∨ labels y ⊆ labels x) :
    ∃ K ⊆ A, StableVertices D (K : Set V) ∧
      ∀ x ∈ A, x ∈ K ∨ ∃ y ∈ K, D.Adj x y := by
  apply ranked_kernel D (fun v => (labels v).card) A
  intro x hx y hy arc
  have htail : color x y ∈ labels x := (label x _).mpr ⟨y,arc,rfl⟩
  have hhead : color x y ∉ labels y := by
    intro h
    obtain ⟨z,edge,eq⟩ := (label y _).mp h
    exact noRepeat x y z arc edge eq.symm
  rcases chain x hx y hy with sub | sub
  · exact (hhead (sub htail)).elim
  · exact Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr ⟨sub,fun e => hhead (e ▸ htail)⟩)

theorem cover_by_label_chains {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k n : ℕ} (color : V → V → Fin k)
    (noRepeat : ∀ x y z, D.Adj x y → D.Adj y z → color x y ≠ color y z)
    (labels : V → Finset (Fin k))
    (label : ∀ x i, i ∈ labels x ↔ ∃ y, D.Adj x y ∧ color x y = i)
    (parts : Fin n → Finset V) (cover : ∀ x, ∃ i, x ∈ parts i)
    (chain : ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, labels x ⊆ labels y ∨ labels y ⊆ labels x) :
    ReachesUnion D color n := by
  classical
  choose K sub stable direct using
    fun i => kernel_on_label_chain D color noRepeat (parts i) labels label (chain i)
  refine ⟨fun i => (K i : Set V),stable,?_⟩
  intro x
  obtain ⟨i,hi⟩ := cover x
  rcases direct i x hi with h | ⟨y,hy,e⟩
  · exact Or.inl ⟨i,h⟩
  · exact Or.inr ⟨i,y,hy,color x y,Relation.TransGen.single ⟨e,rfl⟩⟩

#print axioms cover_by_label_chains

end ChainKernel
